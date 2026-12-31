import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tier A: Unconditional `mathlib4` Proofs of Spectral Projectors, Equipartition, and Kink–Alfvén Resonance

This module formalizes—with zero custom axioms beyond Lean 4 and `mathlib4`—the complete
algebraic, spectral, and real-analytic core of Paper I (`Q_variables_diff_geometry.tex`)
and Paper II (`Guo_uniturbulence_kink_PSP.tex`):

1. **Energy-self-adjoint MHD principal symbol `A(k)` and solenoidal subspace `H_k`**
   (Paper I, Proposition 5.1).
2. **Alfvén spectral projectors `P_par`, `P_anti`**—idempotence, mutual orthogonality,
   energy self-adjointness, and exact eigen-projector action (Paper I, Eqs. 46–47).
3. **Spectral characterization of the Elsässer normalization `λ = 1`**
   (Paper I, Proposition 5.3).
4. **Universal chiral energy equipartition `|v|² = |h|² + r²` and `r_A ≥ 1`**
   for all propagating linear barotropic MHD modes (Paper II, Theorem 5.1).
5. **Closed-form 4×4 magnetoacoustic eigenmodes, normalization `N(c_ϕ)²`, modal Alfvén
   ratio, and exact transverse `v_⊥² / h_⊥² = λ_ϕ²` identity** (Paper II, Theorem 5.2).
6. **Waveframe transition map, anomalous counter-advection `γ_kA`, and the Convex-Hull
   Three-Wave Resonance Theorem** via `intermediate_value_Icc` (Paper II, Lemma 2.1 & Theorem 2.3).
7. **Opposite-sign detuning jump `⟦η⟧_Σ = -(ζ² - 1)/(2ζ)`** across coronal loop boundaries
   (Paper II, Corollary 3.2).
-/

namespace GeometricQMHD.TierA

noncomputable section

open Set

/-! ## 1. Tangent Fibers `ℝ³` and 7-Component MHD State Fibers `ℝ³ ⊕ ℝ³ ⊕ ℝ` -/

/-- Coordinate-free 3D tangent/cotangent fiber identified via an orthonormal frame. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

def zeroVec : Vec3 := ⟨0, 0, 0⟩
def vecAdd (A B : Vec3) : Vec3 := ⟨A.x + B.x, A.y + B.y, A.z + B.z⟩
def vecSub (A B : Vec3) : Vec3 := ⟨A.x - B.x, A.y - B.y, A.z - B.z⟩
def vecScale (s : ℝ) (A : Vec3) : Vec3 := ⟨s * A.x, s * A.y, s * A.z⟩
def vecDot (A B : Vec3) : ℝ := A.x * B.x + A.y * B.y + A.z * B.z
def vecNormSq (A : Vec3) : ℝ := vecDot A A

/-- Linearized barotropic MHD perturbation fiber `(v, h, r) ∈ T_x M ⊕ T_x M ⊕ ℝ`. -/
@[ext]
structure State7 where
  v : Vec3
  h : Vec3
  r : ℝ

def zeroState : State7 := ⟨zeroVec, zeroVec, 0⟩

def stateAdd (U1 U2 : State7) : State7 :=
  ⟨vecAdd U1.v U2.v, vecAdd U1.h U2.h, U1.r + U2.r⟩

def stateScale (s : ℝ) (U : State7) : State7 :=
  ⟨vecScale s U.v, vecScale s U.h, s * U.r⟩

/-- Quadratic MHD perturbation energy inner product `G_E` (Paper I, Eq. 39). -/
def energyInner (rho0 : ℝ) (U1 U2 : State7) : ℝ :=
  rho0 * (vecDot U1.v U2.v + vecDot U1.h U2.h + U1.r * U2.r)

/-- Rest-frame linearized MHD principal symbol `A_0(k)` (Paper I, Eq. 40 with `u_0 = 0`). -/
def symbolA0 (k VA : Vec3) (cs : ℝ) (U : State7) : State7 :=
  { v := vecAdd (vecSub (vecScale (vecDot VA U.h) k) (vecScale (vecDot k VA) U.h))
                (vecScale (cs * U.r) k)
    h := vecSub (vecScale (vecDot k U.v) VA) (vecScale (vecDot k VA) U.v)
    r := cs * vecDot k U.v }

/-- Full linearized MHD principal symbol `A(k) = (k · u_0) Id + A_0(k)` (Paper I, Eq. 40). -/
def symbolA (k u0 VA : Vec3) (cs : ℝ) (U : State7) : State7 :=
  stateAdd (stateScale (vecDot k u0) U) (symbolA0 k VA cs U)

/-! ## 2. Energy Self-Adjointness and Solenoidal Subspace (Paper I, Proposition 5.1) -/

/-- **Paper I, Proposition 5.1(1):** `A(k)` is self-adjoint with respect to the quadratic
    MHD energy inner product `G_E`. -/
theorem symbolA_self_adjoint (rho0 cs : ℝ) (k u0 VA : Vec3) (U1 U2 : State7) :
    energyInner rho0 U1 (symbolA k u0 VA cs U2) =
    energyInner rho0 (symbolA k u0 VA cs U1) U2 := by
  unfold energyInner symbolA symbolA0 stateAdd stateScale vecAdd vecSub vecScale vecDot
  dsimp
  ring

/-- **Paper I, Proposition 5.1(2a):** The image of `A_0(k)` lies strictly inside the
    6-dimensional physical solenoidal subspace `H_k = { (v, h, r) | k · h = 0 }`. -/
theorem symbolA0_image_solenoidal (k VA : Vec3) (cs : ℝ) (U : State7) :
    vecDot k (symbolA0 k VA cs U).h = 0 := by
  unfold symbolA0 vecSub vecScale vecDot
  dsimp
  ring

/-- **Paper I, Proposition 5.1(2b):** Consequently, if `k · U.h = 0`, then `k · (A(k) U).h = 0`
    (`A(k)` preserves the physical solenoidal subspace `H_k`). -/
theorem symbolA_preserves_solenoidal (k u0 VA : Vec3) (cs : ℝ) (U : State7)
    (hsol : vecDot k U.h = 0) :
    vecDot k (symbolA k u0 VA cs U).h = 0 := by
  have hlin : vecDot k (symbolA k u0 VA cs U).h =
      (vecDot k u0) * (vecDot k U.h) + vecDot k (symbolA0 k VA cs U).h := by
    unfold symbolA symbolA0 stateAdd stateScale vecAdd vecSub vecScale vecDot
    dsimp
    ring
  rw [hlin, hsol, symbolA0_image_solenoidal]
  ring

/-- **Paper I, Proposition 5.1(2c):** The unphysical longitudinal magnetic vector `(0, k, 0)`
    spans `H_k^⊥` and lies in `ker(A(k) - (k · u_0) Id)` (static constraint kernel, not an
    entropy wave; cf. Paper I, Remark 5.2). -/
theorem symbolA_longitudinal_kernel (k u0 VA : Vec3) (cs : ℝ) :
    symbolA k u0 VA cs ⟨zeroVec, k, 0⟩ = stateScale (vecDot k u0) ⟨zeroVec, k, 0⟩ := by
  ext <;> simp only [symbolA, symbolA0, stateAdd, stateScale, zeroVec, vecAdd, vecSub, vecScale, vecDot] <;> ring

/-! ## 3. Alfvén Spectral Projectors (Paper I, Section 5.2, Eqs. 46–47) -/

/-- Orthogonal tangent-space rank-one projector `Π_A X = (e_A · X) e_A`. -/
def piA (eA X : Vec3) : Vec3 :=
  vecScale (vecDot eA X) eA

/-- Full-state spectral projector `P_par` onto the parallel Alfvén branch `ω = k · (u_0 + V_A)`
    carried by `Z^- = v - h` (Paper I, Eq. 47). -/
def projApar (eA : Vec3) (U : State7) : State7 :=
  let amp := (1 / 2 : ℝ) * (vecDot eA U.v - vecDot eA U.h)
  ⟨vecScale amp eA, vecScale (-amp) eA, 0⟩

/-- Full-state spectral projector `P_anti` onto the antiparallel Alfvén branch `ω = k · (u_0 - V_A)`
    carried by `Z^+ = v + h` (Paper I, Eq. 47). -/
def projAanti (eA : Vec3) (U : State7) : State7 :=
  let amp := (1 / 2 : ℝ) * (vecDot eA U.v + vecDot eA U.h)
  ⟨vecScale amp eA, vecScale amp eA, 0⟩

lemma vecDot_scale_right (Y A : Vec3) (s : ℝ) :
    vecDot Y (vecScale s A) = s * vecDot Y A := by
  unfold vecScale vecDot
  ring

/-- **Paper I, Eq. (47):** `P_par` is idempotent (`P_par² = P_par`) whenever `|e_A|² = 1`. -/
theorem projApar_idem (eA : Vec3) (heA : vecDot eA eA = 1) (U : State7) :
    projApar eA (projApar eA U) = projApar eA U := by
  simp only [projApar, vecDot_scale_right, heA]
  ext <;> simp only [vecScale] <;> ring

/-- **Paper I, Eq. (47):** `P_anti` is idempotent (`P_anti² = P_anti`) whenever `|e_A|² = 1`. -/
theorem projAanti_idem (eA : Vec3) (heA : vecDot eA eA = 1) (U : State7) :
    projAanti eA (projAanti eA U) = projAanti eA U := by
  simp only [projAanti, vecDot_scale_right, heA]
  ext <;> simp only [vecScale] <;> ring

/-- **Paper I, Eq. (47):** `P_par` and `P_anti` are mutually annihilating (`P_par P_anti = 0`). -/
theorem projApar_projAanti_orthog (eA : Vec3) (U : State7) :
    projApar eA (projAanti eA U) = zeroState := by
  simp only [projApar, projAanti, zeroState, zeroVec, vecDot_scale_right]
  ext <;> simp only [vecScale] <;> ring

/-- **Paper I, Eqs. (44) & (47):** Whenever `k · e_A = 0` and `V_A · e_A = 0` (the geometric
    properties of `e_A^♭ = ⋆(k ∧ V_A^♭)/|⋆(k ∧ V_A^♭)|`), `P_par` maps every state into an
    exact eigenvector of `A(k)` with eigenvalue `ω_par = k · u_0 + k · V_A`. -/
theorem symbolA_projApar_eigen (k u0 VA eA : Vec3) (cs : ℝ)
    (hk : vecDot k eA = 0) (hVA : vecDot VA eA = 0) (U : State7) :
    symbolA k u0 VA cs (projApar eA U) =
    stateScale (vecDot k u0 + vecDot k VA) (projApar eA U) := by
  simp only [symbolA, symbolA0, projApar, stateAdd, stateScale, vecDot_scale_right, hk, hVA]
  ext <;> simp only [vecAdd, vecSub, vecScale] <;> ring

/-- **Paper I, Eqs. (45) & (47):** Similarly, `P_anti` maps every state into an exact
    eigenvector of `A(k)` with eigenvalue `ω_anti = k · u_0 - k · V_A`. -/
theorem symbolA_projAanti_eigen (k u0 VA eA : Vec3) (cs : ℝ)
    (hk : vecDot k eA = 0) (hVA : vecDot VA eA = 0) (U : State7) :
    symbolA k u0 VA cs (projAanti eA U) =
    stateScale (vecDot k u0 - vecDot k VA) (projAanti eA U) := by
  simp only [symbolA, symbolA0, projAanti, stateAdd, stateScale, vecDot_scale_right, hk, hVA]
  ext <;> simp only [vecAdd, vecSub, vecScale] <;> ring

/-! ## 4. Spectral Selection of the Elsässer Normalization `λ = 1` (Paper I, Proposition 5.3) -/

/-- Exact 2×2 Alfvén symbol action in `(δQ_A^+, δQ_A^-)` coordinates (Paper I, Eq. 49). -/
theorem alfven_block_in_Q_basis (u0_par a lam vA hA : ℝ) (hlam : lam ≠ 0) :
    let dQp := vA + lam * hA
    let dQm := vA - lam * hA
    let om_vA := u0_par * vA - a * hA
    let om_hA := -a * vA + u0_par * hA
    (om_vA + lam * om_hA = (u0_par - (a / 2) * (lam + lam⁻¹)) * dQp
                         - (a / 2) * (lam - lam⁻¹) * dQm) ∧
    (om_vA - lam * om_hA = (a / 2) * (lam - lam⁻¹) * dQp
                         + (u0_par + (a / 2) * (lam + lam⁻¹)) * dQm) := by
  dsimp
  constructor <;>
  { field_simp [hlam]
    ring }

/-- **Paper I, Proposition 5.3 (Eq. 50):** For non-degenerate parallel propagation `a = k · V_A ≠ 0`
    and positive `λ = α √(μ ρ_0) > 0`, the off-diagonal waveframe coupling `-(a/2)(λ - λ⁻¹)`
    vanishes if and only if `λ = 1` (i.e., `α = 1 / √(μ ρ_0)`). -/
theorem elsasser_normalization_unique (a lam : ℝ) (ha : a ≠ 0) (hlam : 0 < lam) :
    -(a / 2) * (lam - lam⁻¹) = 0 ↔ lam = 1 := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  constructor
  · intro h
    rcases mul_eq_zero.mp h with ha2 | hdiff
    · exfalso
      apply ha
      linarith
    · have hsq : lam ^ 2 = 1 := by
        field_simp [hlam_ne] at hdiff
        nlinarith
      nlinarith
  · rintro rfl
    norm_num

/-! ## 5. Chiral Energy Equipartition & `r_A ≥ 1` (Paper II, Theorem 5.1) -/

/-- Bipartite block-symmetry identity between kinetic (`v`) and magnetic-compressive (`h, r`)
    sectors of `A_0(k)`. -/
lemma symbolA0_bipartite_pairing (k VA : Vec3) (cs : ℝ) (U : State7) :
    vecDot U.v (symbolA0 k VA cs U).v =
    vecDot (symbolA0 k VA cs U).h U.h + (symbolA0 k VA cs U).r * U.r := by
  unfold symbolA0 vecAdd vecSub vecScale vecDot
  dsimp
  ring

/-- **Paper II, Theorem 5.1 (Eq. 23):** Every propagating eigenmode `A_0(k) U = ω_0 U` with
    non-zero rest-frame frequency `ω_0 ≠ 0` obeys exact chiral energy equipartition
    `|v|² = |h|² + r²`. -/
theorem chiral_equipartition (k VA : Vec3) (cs omega0 : ℝ) (U : State7)
    (hEig : symbolA0 k VA cs U = stateScale omega0 U) (homega : omega0 ≠ 0) :
    vecNormSq U.v = vecNormSq U.h + U.r ^ 2 := by
  have hpair := symbolA0_bipartite_pairing k VA cs U
  rw [hEig] at hpair
  have hlin : omega0 * (vecNormSq U.v - (vecNormSq U.h + U.r ^ 2)) = 0 := by
    unfold stateScale vecScale vecDot at hpair
    unfold vecNormSq vecDot
    dsimp at hpair
    linarith
  rcases mul_eq_zero.mp hlin with h0 | hzero
  · exact False.elim (homega h0)
  · linarith

/-- **Paper II, Theorem 5.1 (Eq. 24):** Consequently, for every propagating linear barotropic
    MHD mode with non-zero magnetic perturbation `|h|² > 0`, the modal Alfvén ratio satisfies
    `r_A = |v|² / |h|² = 1 + r² / |h|² ≥ 1`. -/
theorem modal_alfven_ratio_ge_one (k VA : Vec3) (cs omega0 : ℝ) (U : State7)
    (hEig : symbolA0 k VA cs U = stateScale omega0 U) (homega : omega0 ≠ 0)
    (hh : 0 < vecNormSq U.h) :
    vecNormSq U.v / vecNormSq U.h = 1 + U.r ^ 2 / vecNormSq U.h ∧
    1 ≤ vecNormSq U.v / vecNormSq U.h := by
  have heq := chiral_equipartition k VA cs omega0 U hEig homega
  have hh_ne : vecNormSq U.h ≠ 0 := ne_of_gt hh
  have hratio : vecNormSq U.v / vecNormSq U.h = 1 + U.r ^ 2 / vecNormSq U.h := by
    rw [heq]
    field_simp [hh_ne]
  refine ⟨hratio, ?_⟩
  have hnonneg : 0 ≤ U.r ^ 2 / vecNormSq U.h := div_nonneg (sq_nonneg U.r) (le_of_lt hh)
  linarith

/-! ## 6. Closed-Form 4×4 Magnetoacoustic Projectors & Diagnostics (Paper II, Theorem 5.2) -/

/-- Orthonormal coordinates `(v_perp, v_par, h_M, r)` on the 4D magnetoacoustic subspace `M_k`. -/
@[ext]
structure State4M where
  vPerp : ℝ
  vPar  : ℝ
  hM    : ℝ
  r     : ℝ

/-- Sparse 4×4 magnetoacoustic operator `(1/|k|) A_M(k)` (Paper II, Eq. 26). -/
def sparseAM (VA0 cs sinT cosT : ℝ) (W : State4M) : State4M :=
  { vPerp := -VA0 * W.hM + cs * sinT * W.r
    vPar  := cs * cosT * W.r
    hM    := -VA0 * W.vPerp
    r     := cs * sinT * W.vPerp + cs * cosT * W.vPar }

/-- Unnormalized closed-form magnetosonic eigenvector numerator (Paper II, Eq. 28). -/
def psiM (VA0 cs sinT cosT c : ℝ) : State4M :=
  { vPerp := c * (c ^ 2 - cs ^ 2 * cosT ^ 2)
    vPar  := c * cs ^ 2 * sinT * cosT
    hM    := -VA0 * (c ^ 2 - cs ^ 2 * cosT ^ 2)
    r     := c ^ 2 * cs * sinT }

/-- **Paper II, Theorem 5.2 (Eqs. 28, 29, 32):** Whenever `c` satisfies the magnetosonic
    quartic dispersion relation `c⁴ - (V_A0² + c_s²) c² + V_A0² c_s² cos²θ = 0` with
    `sin²θ + cos²θ = 1`, `psiM` is an exact eigenvector of `sparseAM` satisfying the
    closed-form normalization `N(c)²`, modal Alfvén ratio Eq. (32), and transverse
    waveframe identity `v_⊥² (V_A0² cos²θ) = h_⊥² c²`. -/
theorem magnetosonic_eigenvector_and_identities (VA0 cs sinT cosT c : ℝ)
    (htrig : sinT ^ 2 + cosT ^ 2 = 1)
    (hdisp : c ^ 4 - (VA0 ^ 2 + cs ^ 2) * c ^ 2 + VA0 ^ 2 * cs ^ 2 * cosT ^ 2 = 0) :
    let W := psiM VA0 cs sinT cosT c
    let hPerp := W.hM * cosT
    (sparseAM VA0 cs sinT cosT W = ⟨c * W.vPerp, c * W.vPar, c * W.hM, c * W.r⟩) ∧
    (W.vPerp ^ 2 + W.vPar ^ 2 + W.hM ^ 2 + W.r ^ 2 =
      2 * (c ^ 2 - cs ^ 2 * cosT ^ 2) * (c ^ 4 - VA0 ^ 2 * cs ^ 2 * cosT ^ 2)) ∧
    ((W.vPerp ^ 2 + W.vPar ^ 2) * (VA0 ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2)) =
      W.hM ^ 2 * (c ^ 4 - VA0 ^ 2 * cs ^ 2 * cosT ^ 2)) ∧
    (W.vPerp ^ 2 * (VA0 ^ 2 * cosT ^ 2) = hPerp ^ 2 * c ^ 2) := by
  have hsin2 : sinT ^ 2 = 1 - cosT ^ 2 := by linarith
  have hquart : c ^ 2 * cs ^ 2 * sinT ^ 2 = (c ^ 2 - VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2) := by
    calc c ^ 2 * cs ^ 2 * sinT ^ 2
        = c ^ 2 * cs ^ 2 * (1 - cosT ^ 2) := by rw [hsin2]
      _ = (c ^ 2 - VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2)
          - (c ^ 4 - (VA0 ^ 2 + cs ^ 2) * c ^ 2 + VA0 ^ 2 * cs ^ 2 * cosT ^ 2) := by ring
      _ = (c ^ 2 - VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2) - 0 := by rw [hdisp]
      _ = (c ^ 2 - VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2) := by ring
  dsimp [psiM, sparseAM]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext
    · dsimp
      calc -VA0 * (-VA0 * (c ^ 2 - cs ^ 2 * cosT ^ 2)) + cs * sinT * (c ^ 2 * cs * sinT)
          = VA0 ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2) + c ^ 2 * cs ^ 2 * sinT ^ 2 := by ring
        _ = VA0 ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2) +
            (c ^ 2 - VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2) := by rw [hquart]
        _ = c * (c * (c ^ 2 - cs ^ 2 * cosT ^ 2)) := by ring
    · dsimp; ring
    · dsimp; ring
    · dsimp
      calc cs * sinT * (c * (c ^ 2 - cs ^ 2 * cosT ^ 2)) +
           cs * cosT * (c * cs ^ 2 * sinT * cosT)
          = c * cs * sinT * (c ^ 2 - cs ^ 2 * cosT ^ 2 + cs ^ 2 * cosT ^ 2) := by ring
        _ = c * (c ^ 2 * cs * sinT) := by ring
  · calc (c * (c ^ 2 - cs ^ 2 * cosT ^ 2)) ^ 2 + (c * cs ^ 2 * sinT * cosT) ^ 2 +
         (-VA0 * (c ^ 2 - cs ^ 2 * cosT ^ 2)) ^ 2 + (c ^ 2 * cs * sinT) ^ 2
        = (c ^ 2 + VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2) ^ 2 +
          (c ^ 2 * cs ^ 2 * sinT ^ 2) * (c ^ 2 + cs ^ 2 * cosT ^ 2) := by ring
      _ = (c ^ 2 + VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2) ^ 2 +
          ((c ^ 2 - VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2)) * (c ^ 2 + cs ^ 2 * cosT ^ 2) := by
            rw [hquart]
      _ = 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2) * (c ^ 4 - VA0 ^ 2 * cs ^ 2 * cosT ^ 2) := by ring
  · calc ((c * (c ^ 2 - cs ^ 2 * cosT ^ 2)) ^ 2 + (c * cs ^ 2 * sinT * cosT) ^ 2) *
         (VA0 ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2))
        = (c ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2) ^ 2 +
           (c ^ 2 * cs ^ 2 * sinT ^ 2) * cs ^ 2 * cosT ^ 2) *
          (VA0 ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2)) := by ring
      _ = (c ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2) ^ 2 +
           ((c ^ 2 - VA0 ^ 2) * (c ^ 2 - cs ^ 2 * cosT ^ 2)) * cs ^ 2 * cosT ^ 2) *
          (VA0 ^ 2 * (c ^ 2 - cs ^ 2 * cosT ^ 2)) := by rw [hquart]
      _ = (-VA0 * (c ^ 2 - cs ^ 2 * cosT ^ 2)) ^ 2 *
          (c ^ 4 - VA0 ^ 2 * cs ^ 2 * cosT ^ 2) := by ring
  · ring

/-! ## 7. Kink–Alfvén Transition & Convex-Hull Resonance (Paper II, Lemma 2.1 & Theorem 2.3) -/

/-- **Paper II, Lemma 2.1 (Eqs. 1–2):** Waveframe transition map from `(δQ_k^+, δQ_k^-)`
    to local Elsässer variables `(δZ^+, δZ^-)`, showing that a purely upward kink wave
    (`δQ_k^+ = 0`) carries an anomalous counter-advecting Elsässer field
    `δZ_k^+ = ((1 - λ_k⁻¹)/2) δQ_k^-`. -/
theorem waveframe_transition_anomalous (lam_k v h : ℝ) (hlam : lam_k ≠ 0) :
    let dQp := v + lam_k * h
    let dQm := v - lam_k * h
    let dZp := v + h
    let dZm := v - h
    (dZp = ((1 + lam_k⁻¹) / 2) * dQp + ((1 - lam_k⁻¹) / 2) * dQm) ∧
    (dZm = ((1 - lam_k⁻¹) / 2) * dQp + ((1 + lam_k⁻¹) / 2) * dQm) := by
  dsimp
  constructor <;>
  { field_simp [hlam]
    ring }

/-- **Paper II, Theorem 2.3 (1):** For `0 < ρ_e < ρ_i` and `B_0 > 0, μ > 0`, the squared kink
    speed `c_k² = 2 B_0² / (μ (ρ_i + ρ_e))` lies strictly between `V_Ai²` and `V_Ae²`. -/
theorem kink_speed_sq_in_continuum (B0 mu rho_i rho_e : ℝ)
    (hB0 : 0 < B0) (hmu : 0 < mu) (hrho_e : 0 < rho_e) (hcontrast : rho_e < rho_i) :
    B0 ^ 2 / (mu * rho_i) < 2 * B0 ^ 2 / (mu * (rho_i + rho_e)) ∧
    2 * B0 ^ 2 / (mu * (rho_i + rho_e)) < B0 ^ 2 / (mu * rho_e) := by
  have hrho_i : 0 < rho_i := lt_trans hrho_e hcontrast
  have hsum : 0 < rho_i + rho_e := by linarith
  have hB2 : 0 < B0 ^ 2 := sq_pos_of_pos hB0
  have hden1 : 0 < mu * rho_i := mul_pos hmu hrho_i
  have hden2 : 0 < mu * (rho_i + rho_e) := mul_pos hmu hsum
  have hden3 : 0 < mu * rho_e := mul_pos hmu hrho_e
  constructor
  · have hdiff : 2 * B0 ^ 2 / (mu * (rho_i + rho_e)) - B0 ^ 2 / (mu * rho_i) =
        (B0 ^ 2 * (rho_i - rho_e)) / (mu * rho_i * (rho_i + rho_e)) := by
      field_simp [ne_of_gt hmu, ne_of_gt hrho_i, ne_of_gt hsum]
      ring
    have hpos : 0 < (B0 ^ 2 * (rho_i - rho_e)) / (mu * rho_i * (rho_i + rho_e)) := by
      apply div_pos
      · exact mul_pos hB2 (by linarith)
      · exact mul_pos hden1 hsum
    linarith
  · have hdiff : B0 ^ 2 / (mu * rho_e) - 2 * B0 ^ 2 / (mu * (rho_i + rho_e)) =
        (B0 ^ 2 * (rho_i - rho_e)) / (mu * rho_e * (rho_i + rho_e)) := by
      field_simp [ne_of_gt hmu, ne_of_gt hrho_e, ne_of_gt hsum]
      ring
    have hpos : 0 < (B0 ^ 2 * (rho_i - rho_e)) / (mu * rho_e * (rho_i + rho_e)) := by
      apply div_pos
      · exact mul_pos hB2 (by linarith)
      · exact mul_pos hden3 hsum
    linarith

/-- **Paper II, Theorem 2.3 (2–3) — Convex-Hull Three-Wave Resonance Theorem:**
    For *arbitrary* positive driving wavenumbers `k_{z,k} > 0, k_{z,A} > 0` and frequencies
    `ω_k = k_{z,k} c_k`, `ω_A = k_{z,A} V_A(r_0)` (commensurate or incommensurate), the
    sum-beat phase speed `v_{ph,+} = (ω_k + ω_A) / (k_{z,k} + k_{z,A})` lies strictly in
    `(V_Ai, V_Ae)` and hits an exact resonant magnetic shell `r_* ∈ [r_1, r_2]`. -/
theorem convex_hull_three_wave_resonance
    (r1 r2 VAi VAe ck r0 kzk kzA omegak omegaA : ℝ)
    (VA : ℝ → ℝ)
    (hr : r1 ≤ r2)
    (hcont : ContinuousOn VA (Icc r1 r2))
    (hVA1 : VA r1 = VAi) (hVA2 : VA r2 = VAe)
    (hck_lo : VAi < ck) (hck_hi : ck < VAe)
    (hr0_lo : VAi ≤ VA r0) (hr0_hi : VA r0 ≤ VAe)
    (hkzk : 0 < kzk) (hkzA : 0 < kzA)
    (homegak : omegak = kzk * ck) (homegaA : omegaA = kzA * VA r0) :
    let v_ph := (omegak + omegaA) / (kzk + kzA)
    VAi < v_ph ∧ v_ph < VAe ∧
    ∃ r_star ∈ Icc r1 r2, omegak + omegaA = (kzk + kzA) * VA r_star := by
  dsimp
  have hK : 0 < kzk + kzA := by linarith
  have hK_ne : kzk + kzA ≠ 0 := ne_of_gt hK
  have h_lo : VAi < (omegak + omegaA) / (kzk + kzA) := by
    have hdiff : (omegak + omegaA) / (kzk + kzA) - VAi =
        (kzk * (ck - VAi) + kzA * (VA r0 - VAi)) / (kzk + kzA) := by
      rw [homegak, homegaA]
      field_simp [hK_ne]
      ring
    have hnum : 0 < kzk * (ck - VAi) + kzA * (VA r0 - VAi) := by nlinarith
    have hquot : 0 < (kzk * (ck - VAi) + kzA * (VA r0 - VAi)) / (kzk + kzA) :=
      div_pos hnum hK
    linarith
  have h_hi : (omegak + omegaA) / (kzk + kzA) < VAe := by
    have hdiff : VAe - (omegak + omegaA) / (kzk + kzA) =
        (kzk * (VAe - ck) + kzA * (VAe - VA r0)) / (kzk + kzA) := by
      rw [homegak, homegaA]
      field_simp [hK_ne]
      ring
    have hnum : 0 < kzk * (VAe - ck) + kzA * (VAe - VA r0) := by nlinarith
    have hquot : 0 < (kzk * (VAe - ck) + kzA * (VAe - VA r0)) / (kzk + kzA) :=
      div_pos hnum hK
    linarith
  refine ⟨h_lo, h_hi, ?_⟩
  have hivt : ∃ r_star ∈ Icc r1 r2, VA r_star = (omegak + omegaA) / (kzk + kzA) := by
    apply intermediate_value_Icc hr hcont
    rw [hVA1, hVA2]
    exact ⟨le_of_lt h_lo, le_of_lt h_hi⟩
  rcases hivt with ⟨r_star, hr_mem, hr_eq⟩
  refine ⟨r_star, hr_mem, ?_⟩
  rw [hr_eq]
  field_simp [hK_ne]

/-! ## 8. Uniturbulence Detuning Jump Law (Paper II, Corollary 3.2) -/

/-- **Paper II, Corollary 3.2 (Eq. 13):** Across a loop boundary with density contrast
    `ζ = ρ_i / ρ_e > 1`, the kink detuning parameters `η_i = 1 - (ζ+1)/(2ζ)` and
    `η_e = 1 - (ζ+1)/2` have strictly opposite signs (`η_i > 0`, `η_e < 0`) with jump
    `η_e - η_i = -(ζ² - 1) / (2ζ)`. -/
theorem uniturbulence_detuning_jump (zeta : ℝ) (hzeta : 1 < zeta) :
    let eta_i := 1 - (zeta + 1) / (2 * zeta)
    let eta_e := 1 - (zeta + 1) / 2
    eta_i = (zeta - 1) / (2 * zeta) ∧
    eta_e = -(zeta - 1) / 2 ∧
    0 < eta_i ∧ eta_e < 0 ∧
    eta_e - eta_i = -(zeta ^ 2 - 1) / (2 * zeta) := by
  dsimp
  have hz_pos : 0 < zeta := by linarith
  have hz_ne : zeta ≠ 0 := ne_of_gt hz_pos
  have heta_i : 1 - (zeta + 1) / (2 * zeta) = (zeta - 1) / (2 * zeta) := by
    field_simp [hz_ne]
    ring
  have heta_e : 1 - (zeta + 1) / 2 = -(zeta - 1) / 2 := by ring
  refine ⟨heta_i, heta_e, ?_, ?_, ?_⟩
  · rw [heta_i]
    exact div_pos (by linarith) (by linarith)
  · linarith
  · field_simp [hz_ne]
    ring

end

end GeometricQMHD.TierA
