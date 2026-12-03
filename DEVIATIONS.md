# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `oeis-a172470`
- **Original Source**: [https://oeis.org/A172470](https://oeis.org/A172470) (OEIS A172470 open conjecture (posed by Stephen Crowley in 2010))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_oeis_a172470.lean`](lean/OMAStatements/S_oeis_a172470.lean)
- **Statement Author**: `@hulkholden` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_oeis_a172470.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_oeis_a172470.main` (`proof`)
- **Proof SHA-256**: `cbf887dab8e21c5c226ef3a2cb13d11c87b4b932fe1c0da90b8a6b6aa9a5bed4`

## Frozen Main Theorem (`lean/OMAStatements/S_oeis_a172470.lean`)

```lean
theorem main : ∀ n : ℕ, 1 ≤ n →
    a172468 (n + 1) - a172468 n = 9 ∨
    a172468 (n + 1) - a172468 n = 52 ∨
    a172468 (n + 1) - a172468 n = 61 := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to Crowley's three-gap conjecture for A172468/A172470 using the OEIS floor and half-integer rounding conventions.
- **Proof Technique Summary**: Establishes monotone step bounds on Im W_n(-ln(2)/2) combined with unimodular Farey approximation of 1/ln(2) to lock all gaps into {9, 52, 61}.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/oeis-a172470.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_oeis_a172470.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
