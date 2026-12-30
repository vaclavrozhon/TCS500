"""Publish TCS500 solution progress by date and research area."""
from collections import Counter, defaultdict
from datetime import date
from html import escape
import json
from string import Template
from urllib.parse import urlencode

from logistic_fit import raw_logistic_fit
from paths import WEB


STATUSES = (
    ('lean', 'Lean-verified'),
    ('likely', 'Public solution likely'),
    ('uncertain', 'Uncertain'),
    ('open', 'Likely open'),
)


def percentage(count, total):
    return f'{100 * count / total:.1f}'.removesuffix('.0') + '%' if total else '0%'


def area_bar(name, counts, href=None):
    total = sum(counts.values())
    segments, values, descriptions = [], [], []
    for key, label in STATUSES:
        count = counts[key]
        value = f'{count} ({percentage(count, total)})'
        if count:
            segments.append(f'<span class="status-{key}" style="flex-grow:{count}"></span>')
        values.append(f'<div><dt>{label}</dt><dd>{value}</dd></div>')
        descriptions.append(f'{label} {value}')

    label = escape(name)
    link = f'<a href="{escape(href, quote=True)}">{label}</a>' if href else f'<strong>{label}</strong>'
    description = escape(f'{name}, {total} problems. ' + ' · '.join(descriptions), quote=True)
    return (f'<li class="area-row"><span class="area-name">{link}</span>'
            f'<details class="bar-details"><summary aria-label="{description}" title="{description}">'
            f'<span class="status-bar" aria-hidden="true">{"".join(segments)}</span></summary>'
            f'<dl class="bar-counts"><div><dt>Total</dt><dd>{total}</dd></div>{"".join(values)}</dl>'
            '</details></li>')


def publication_title(card):
    title = card['title']
    return escape(f"#{card['number']} · {title}" if 'number' in card else title)


def publication_day(iso_day, cards):
    day = date.fromisoformat(iso_day)
    label = f'{day:%B} {day.day}, {day.year}'
    count = '1 problem' if len(cards) == 1 else f'{len(cards)} problems'
    rows = []
    for card in cards:
        assessment = card['solution_assessment']
        proof = assessment.get('lean_proof')
        identifier = escape(card['id'], quote=True)
        title = publication_title(card)
        credit = assessment.get('attribution', {}).get('credit')
        byline = f'<p>{escape(credit)}</p>' if credit else ''
        source = escape(assessment['solution_url'], quote=True)
        attrs = f'aria-describedby="result-{identifier}" target="_blank" rel="noopener noreferrer"'
        if proof and proof['url'] == assessment['solution_url']:
            links = f'<a class="publication-source lean-source" href="{source}" {attrs}>Lean proof</a>'
        else:
            links = f'<a class="publication-source" href="{source}" {attrs}>Source</a>'
            if proof:
                url = escape(proof['url'], quote=True)
                links += f' <a class="lean-source" href="{url}" {attrs}>Lean proof</a>'
        status = 'lean' if proof else 'likely'
        rows.append(
            f'<li><div><a class="publication-title" id="result-{identifier}" '
            f'href="index.html#{identifier}"><i class="status-{status}" aria-hidden="true"></i>{title}</a>'
            f'{byline}</div><span class="publication-links">{links}</span></li>'
        )
    return (f'<section class="publication-day" id="published-{iso_day}" tabindex="-1">'
            f'<header><h2><time datetime="{iso_day}">{label}</time></h2><span>{count}</span></header>'
            f'<ul class="public-solutions">{"".join(rows)}</ul></section>')


def solution_timeline(counts, start, reviewed, total):
    cumulative = sum(count for day, count in counts.items() if day <= start)
    points = [[start, cumulative]]
    for day in sorted(counts):
        if day > start:
            cumulative += counts[day]
            points.append([day, cumulative])
    if reviewed > points[-1][0]:
        points.append([reviewed, cumulative])
    return dict(total=total, points=points)


def progress_page(catalog):
    cards = catalog['cards']
    total = len(cards)
    start = catalog['meta']['cutoff']
    start_day = date.fromisoformat(start)
    reviewed = max((card['solution_assessment']['reviewed_on'] for card in cards), default=start)
    by_area = defaultdict(Counter)
    overall = Counter()
    by_date = defaultdict(list)
    for card in cards:
        assessment = card['solution_assessment']
        flag = assessment['solved']
        if flag is True:
            public_day = assessment['public_date']
            by_date[public_day].append(card)
            status = 'lean' if assessment.get('lean_proof') else 'likely'
        else:
            status = 'open' if flag is False else 'uncertain'
        overall[status] += 1
        by_area[card['area']][status] += 1

    counts = Counter({day: len(group) for day, group in by_date.items()})
    timeline = solution_timeline(counts, start, reviewed, total)
    timeline['raw_fit'] = raw_logistic_fit(timeline['points'], total, reviewed)
    end, cumulative = timeline['points'][-1]

    bars = [area_bar('All areas', overall)]
    for area in catalog['areas']:
        href = 'index.html?' + urlencode({'area': area['area']})
        bars.append(area_bar(area['label'], by_area[area['area']], href))
    legend = [f'<li><span class="status-{key}" aria-hidden="true"></span>'
              f'<a href="index.html?status={key}">{label}</a></li>'
              for key, label in STATUSES]
    day = date.fromisoformat(end)
    template = Template((WEB / 'progress.html').read_text())
    return template.substitute(
        solved=cumulative, total=total, share=percentage(cumulative, total),
        reviewed=end, review_label=f'{day:%B} {day.day}, {day.year}',
        cutoff=start, cutoff_label=f'{start_day:%B} {start_day.day}, {start_day.year}',
        timeline=json.dumps(timeline, separators=(',', ':')),
        status_legend=''.join(legend), area_bars='\n'.join(bars),
        publication_days='\n'.join(publication_day(d, by_date[d]) for d in sorted(by_date, reverse=True))
                         or '<p>No public solutions have been recorded yet.</p>',
    )
