[![Lean 4 Formal Verification](https://github.com/nathanfelipe/geometric-q-mhd-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/nathanfelipe/geometric-q-mhd-lean/actions/workflows/lean_action_ci.yml)

Companion **Lean 4 + `mathlib4`** formalization for our research programme on differential-geometric waveframe ($Q^\pm = u \pm \alpha B$) magnetohydrodynamics:
- **Paper I (Foundations):** [10.5281/zenodo.25823875](https://doi.org/10.5281/zenodo.25823875)
- **Paper II (Applications):** [10.5281/zenodo.25824990](https://doi.org/10.5281/zenodo.25824990)
- **Paper III (Lean 4 Formalization Manuscript):** [10.5281/zenodo.25827158](https://doi.org/10.5281/zenodo.25827158)

# Lean 4 Formalization of Geometric Waveframe (Q) MHD

This directory contains a complete, self-contained **Lean 4 + `mathlib4`** project (`leanprover/lean4:v4.15.0`) machine-checking the core theorems of **Paper I** (https://zenodo.org/records/25823875) and **Paper II** (https://zenodo.org/records/25824990) with **zero `sorry` placeholders**.

## Project Structure

- `lean-toolchain` — Pins Lean to `leanprover/lean4:v4.15.0`.
- `lakefile.toml` — Declares the `GeometricQMHD` library and pins `mathlib` to `v4.15.0`.
- `GeometricQMHD.lean` — Root library file importing both verification tiers.
- `GeometricQMHD/TierA_SpectralAndResonance.lean` — **Tier A (Unconditional `mathlib4` proofs):**
  - Energy self-adjointness of $\mathsf{A}(k)$ and invariance of the solenoidal subspace $\mathcal{H}_k = \{k(h)=0\}$ (`symbolA_self_adjoint`, `symbolA_preserves_solenoidal`, `symbolA_longitudinal_kernel`).
  - Alfvén spectral projectors $\mathsf{P}_{\mathrm{par}}, \mathsf{P}_{\mathrm{anti}}$ (`projApar_idem`, `projAanti_idem`, `projApar_projAanti_orthog`, `symbolA_projApar_eigen`, `symbolA_projAanti_eigen`).
  - Unique spectral selection of the Elsässer normalization $\lambda = 1$ (`alfven_block_in_Q_basis`, `elsasser_normalization_unique`).
  - Universal chiral energy equipartition $|v|^2 = |h|^2 + r^2$ and lower bound $r_A \ge 1$ (`chiral_equipartition`, `modal_alfven_ratio_ge_one`).
  - Closed-form $4\times 4$ magnetoacoustic eigenmodes, exact normalization $\mathcal{N}(c_\phi)^2$, modal Alfvén ratio, and transverse waveframe ratio $v_\perp^2/h_\perp^2 = \lambda_\phi^2$ (`magnetosonic_eigenvector_and_identities`).
  - Anomalous kink–Alfvén transition map and the **Convex-Hull Three-Wave Resonance Theorem** via `intermediate_value_Icc` (`waveframe_transition_anomalous`, `kink_speed_sq_in_continuum`, `convex_hull_three_wave_resonance`).
  - Opposite-sign uniturbulence detuning jump $\llbracket\eta\rrbracket_\Sigma = -(\zeta^2 - 1)/(2\zeta)$ (`uniturbulence_detuning_jump`).
- `GeometricQMHD/TierB_NonlinearAlgebra.lean` — **Tier B (Coordinate-Free Differential-Algebraic Proofs):**
  - `RiemannianMHDContext`: Packages the coordinate-free Leibniz, torsion-freeness, metric-compatibility, and Palais $1$-form axioms on $(M, g, \mathrm{vol})$.
  - Machine-checks the solenoidal constraint (`solenoidal_q_constraint`), mass-divergence continuity (`mass_divergence_continuity`), VMSG24 Eq. (2.14) (`waveframe_continuity_plus`), torsion-free opposite-waveframe advection (`torsion_free_waveframe_advection`), the $\ln(\rho\alpha^2) = 2\ln\lambda$ rescaling connection (`leibniz_rescaling_connection`), **exact equivalence with VMSG24 Eq. (2.26)** (`exact_equivalence_VMSG24_eq226`), and the curved-manifold Weber–Cartan $1$-form identity (`weber_cartan_identity`).

---

## How to Install Lean 4 on macOS and Verify Locally

1. **Install `elan` (the Lean version manager):**
   ```bash
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   source "$HOME/.elan/env"
   ```
   *(Alternatively on macOS with Homebrew: `brew install elan-init && elan toolchain install leanprover/lean4:v4.15.0`.)*

2. **Fetch dependencies and download precompiled `mathlib` binaries** (important: `lake exe cache get` downloads prebuilt `.olean` binaries in ~1–2 minutes instead of compiling `mathlib` from source):
   ```bash
   cd part1_lean_verification/lean_project
   lake update
   lake exe cache get
   ```

3. **Compile and verify all proofs:**
   ```bash
   lake build
   ```
   A clean exit with zero warnings/errors certifies that every theorem in `TierA_SpectralAndResonance.lean` and `TierB_NonlinearAlgebra.lean` has been verified by the Lean 4 kernel.

4. **Interactive inspection:** Open `part1_lean_verification/lean_project` as a workspace folder in VS Code / Cursor / Antigravity with the **Lean 4** extension (`leanprover.lean4`) installed to step through every tactic line interactively in the Lean InfoView panel.
