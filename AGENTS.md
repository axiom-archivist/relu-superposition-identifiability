# Palomar Registry Lean 4.35.0 Engineering Contract

- **Author & License:** Yassir Essai <yassirarchivist@proton.me> | MIT License.
- **Toolchain:** `leanprover/lean4:v4.35.0` using Lean's `module` system (`module` + `@[expose] public section` in every `.lean` file; use `public import Mathlib.Basic.Real.Basic`, never deprecated `Mathlib.Data.Real.Basic`).
- **Pure-Data `Challenge.lean` Law:**
  - `Challenge.lean` must contain ONLY pure data `def`s, pure data `structure`s (ZERO `Prop` proof fields such as `hden : 0 < den`), and the exact compared `theorem` targets (`:= by sorry`) listed in `comparator.json`.
  - ZERO helper theorems/lemmas, ZERO `private` declarations, and ZERO `:= by` inside definitions.
  - Keep `Challenge.lean` <= 300 lines and <= 32 KiB whenever possible.
- **`Solution.lean` Purity Law:**
  - ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`, ZERO `@[extern]` / `@[implemented_by]` / `unsafe`.
  - Permitted axioms strictly within `["propext", "Quot.sound", "Classical.choice"]`.
- **Editorial Alignment (`codex:gpt-6.2-sol` Rule):**
  - Never bundle weak helper lemmas into `comparator.json`.
  - In `formalization.yaml` (`version: "v0.4"`) and `README.md`, state the exact compared Lean theorem types verbatim and separate informal proof constructions, internal witnesses, and scope boundaries cleanly with zero hype.
- **Mandatory Verification Gate Before Push:**
  - NEVER run `git push` until `palomar-check` exits with code `0` (dual C++17 `-Werror` + Python `Fraction` verifiers `drift == 0`, `lake build`, real `leanprover/comparator`, and `lake env lean --trust=0`).
  - Commit `lake-manifest.json`; NEVER commit `.lake/`, `.olean`, `.ilean`, `.o`, `.c`, or secrets.
  - After pushing, report the exact 40-character commit SHA and GitHub Actions `Palomar Preflight` status.
