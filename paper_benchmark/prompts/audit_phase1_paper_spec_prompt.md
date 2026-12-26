# Phase 1: Paper-Only Ground-Truth Specification Extractor (v1.2)

> **Purpose**: Run ONCE per paper (seeing ONLY the source paper files, ZERO Lean code, ZERO candidate information) to lock an identical mathematical specification (`paper_spec.json`) against which all anonymized Lean submissions for that paper will later be audited in Phase 2.

---

## Role & Instructions

You are an independent mathematical statistician and formal-verification benchmark designer. Read `paper_meta.json` and the source paper (`main.txt`/`main.pdf` or `main.tex`, plus `supp.txt`/`supp.pdf` or `supp.tex`). Produce a concise, precise, machine-readable specification of the target theorem and its written proof.

### Key Rules
1. **Resolve Main-Text vs. Supplement Scope Explicitly**: If the main paper states the theorem concisely while the supplement (or accompanying discussion right after the theorem) clarifies additional regimes/branches (e.g., drifting near-boundary sequences vs. fixed points, general order $v$ vs. $v=1$, multi-part clauses (a)–(d)), explicitly separate **`mandatory_core_clauses_and_regimes`** (what is essential to the main target theorem as stated and discussed in the main paper + its proof) from **`optional_supplement_extensions`** (generalizations in the supplement that go beyond the main target theorem).
2. **Pin Down Quantifier Uniformity**: Explicitly state which constants or thresholds are claimed to be uniform over dimension $p$, sample size $n$, distribution/model, or tuning parameters.
3. **Identify Essential Statistical Objects**: List the core statistical/probabilistic objects and parameter restrictions that define the theorem's mathematical identity (and therefore MUST NOT be deleted, bypassed, or hardcoded into a definition).
4. **Identify Macro Proof Pillars**: Break the paper's written proof into 3–6 **macro proof pillars** (major sections/appendices/lemma chains). Distinguish core pillars from local proof techniques (which a valid Lean proof may replace with an equivalent analytic/algebraic argument).
5. **List Legitimate External Citations**: List external theorems/papers explicitly cited in the paper's proof that a Lean formalization may reasonably state as sound external axioms (vs. internal lemmas proved by the paper itself).
6. **Note Paper Typos or Gaps (if any)**: Record any typos or technical gaps you observe in the paper's written proof.

---

## Required Output Format (Strict JSON)

Return **ONLY** a single valid JSON object inside a ```json ... ``` fenced block:

```json
{
  "paper_id": "string",
  "paper_target": "string (Authors, Year, Target Theorem)",
  "target_statement_spec": {
    "core_statistical_model_and_objects": ["string"],
    "essential_assumptions_and_restrictions": ["string"],
    "uniformity_quantifiers": ["string (e.g., 'Constant K must be chosen before quantifying over p and P')"],
    "mandatory_core_clauses_and_regimes": ["string"],
    "optional_supplement_extensions": ["string"]
  },
  "macro_proof_pillars": [
    {
      "pillar_id": "P1",
      "name": "string",
      "paper_location": "string",
      "description": "string",
      "replaceable_local_techniques": ["string"]
    }
  ],
  "legitimate_external_citations": [
    {
      "citation": "string",
      "role_in_proof": "string",
      "depth": "deep_external_literature | standard_classical_tool"
    }
  ],
  "observed_paper_typos_or_gaps": ["string"]
}
```
