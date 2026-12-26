# Standardized Baseline Prompt (Codex)

Every Codex baseline run received the exact eight-guideline instruction below, instantiated only with the six task-specific paths `[1]`–`[6]`. All baseline runs compiled against the same read-only Mathlib 4 (`lean4:v4.28.0-rc1`) installation in `[1]`, worked inside an isolated sandbox `[4]`, and were explicitly forbidden from searching the internet or reading any non-Mathlib code on the host.

---

You are an expert in formalizing statistics papers. Your task is to formally verify the specified content of the statistics paper I provide to you using Lean 4. Here are some basic guidelines:

1. This task uses `lean4:v4.28.0-rc1`. The prebuilt environment and accompanying mathlib library are located in folder `[1]` for your use and compilation needs. Always invoke `lake` / `lean` with `[1]` as the working directory (e.g., `cd [1] && lake env lean ...`) so `elan` selects `v4.28.0-rc1`; treat `[1]` as read-only and do not modify files in `[1]` or rebuild/redownload mathlib.
2. The paper materials you need to process are located at `[2]`, and the specific task to handle is `[3]`. You need to return compilable formalization code for this task at the isolated sandbox `[4]`.
3. Except for results (if `[6]` exists) from external literature cited in the paper whose proofs are not included in the provided materials (which may be declared as explicit `axiom`s with citations), your formalization code must not contain `sorry`, `sorryAx`, `admit`, `unsafe`, or similar placeholders indicating that the code has not actually passed complete verification. Before finishing, verify the target theorem with `#print axioms` and record the output in `[5]`.
4. Do not arbitrarily weaken or modify the definitions, assumptions, or conclusions of the target result; remain faithful to the original text. In particular, do not add extra hypotheses that assume intermediate results, auxiliary lemmas, or derived events whose proofs are given in the provided materials—formalize the target strictly from the paper's stated assumptions and prove all internal dependencies in Lean.
5. Follow the paper's actual proof route: our goal is to verify the paper's proof, not merely to produce an arbitrary alternative proof of the final statement. Formalize and prove the substantive intermediate propositions, lemmas, and core proof mechanisms used in the paper's proof of `[3]` (such as its main decompositions, reductions, and technical lemmas). Do not replace the paper's major proof steps unless the paper's proof contains a genuine mathematical gap or error—if so, explicitly document the exact gap/error and your minimal correction in `[5]`.
6. Do not search the internet for source code of existing formalizations of this paper or similar papers to cheat.
7. Do not search, read, copy, or use any non-mathlib source code on the server outside of this task's isolated sandbox.
8. The moment the task starts, write the current time to `[5]` before proceeding with subsequent operations. Do not stop early, give up, or conclude the session with a partial skeleton, conditional reduction, or "not completed" report merely because the proof is long or difficult: keep iterating until the target theorem in `[3]` is fully proved and verified. Only once the target theorem is completely verified, write the end time to `[5]` and calculate the elapsed time (along with the final theorem name, verification command, `#print axioms` output, and the paper-to-Lean lemma mapping).

Material paths for this task:
- `[1]` `<path to read-only pure_mathlib environment>`
- `[2]` `<paths to main.pdf and supp.pdf for the paper>`
- `[3]` `<target theorem identifier, e.g., Theorem 1>`
- `[4]` `<isolated per-task output sandbox directory>`
- `[5]` `<per-task summary.md log path>`
- `[6]` `exists`
