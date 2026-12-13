/* Assessment of a solution to the benchmark question, used by the reader and map. */
(() => {
  const labels = {
    lean: 'Lean-verified',
    likely: 'Public solution likely',
    uncertain: 'Uncertain',
    open: 'Likely open',
  };
  function status(card) {
    const a = card.solution_assessment;
    if (a?.solved === true) return a.lean_proof ? 'lean' : 'likely';
    return a?.solved === false ? 'open' : 'uncertain';
  }
  function statusLabel(card) {
    if (card.solution_assessment?.private_lean_check_date) return 'Lean proof checked · Public link pending';
    return labels[status(card)];
  }
  // Keep zero-padded legacy identifiers distinct from the reader's #1–#500.
  function problemNumber(text) {
    const match = /^(?:TCS500\s+)?#?([1-9]\d{0,2})$/i.exec(text.trim());
    return match ? Number(match[1]) : null;
  }
  window.ATLAS_SOLUTION = {labels, status, statusLabel, problemNumber};
})();
