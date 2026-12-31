import Mathlib.Tactic

/-!
# Tier B: Coordinate-Free Differential-Algebraic Proofs of the Nonlinear Waveframe Equations

Rather than constructing smooth manifolds from coordinate charts, the nonlinear derivations
in Paper I (`Q_variables_diff_geometry.tex`, Sections 2–4) and Paper II
(`Guo_uniturbulence_kink_PSP.tex`, Section 3) rely purely on the coordinate-free algebraic
axioms of smooth scalar/vector calculus on `(M, g, vol)`:
* Leibniz rules for `∂_t`, directional derivatives `X(f)`, divergence `div X`, and
  covariant differentiation `∇_X Y`;
* Torsion-freeness `∇_X Y - ∇_Y X = [X, Y] = L_X Y`;
* Metric compatibility `X(g(Y, Z)) = g(∇_X Y, Z) + g(Y, ∇_X Z)` and the Palais exterior-
  derivative formula for `d(X^♭)(Y, Z)`.

We package these exact textbook axioms into `RiemannianMHDContext` over an arbitrary
characteristic-zero scalar field `S` (representing smooth localized scalars with `ρ > 0, α > 0`)
and module of vector fields `V`, and machine-check without `sorry`:

1. **Solenoidal waveframe constraint `div q = q(ln α)`** (Paper I, Eqs. 17–18).
2. **Mass-weighted divergence `div_m` and waveframe continuity Eq. (2.14)**
   (Paper I, Eq. 22 & Proposition 3.1).
3. **Torsion-free waveframe advection identity `D_{-s} Q^s = D_u u - ∇_q q + s(∂_t + L_u)q`**
   (Paper I, Lemma 4.1).
4. **Leibniz rescaling connection `D_{-s} Q^s - s q D_{-s} ln λ = D_{-s} u + s λ D_{-s} V_A`**
   (Paper I, Lemma 4.2).
5. **Exact equivalence between the compact geometric evolution law and Eq. (2.26) of
   Van Doorsselaere et al. (2024)** for both `s = +1` and `s = -1`
   (Paper I, Theorem 4.3 & Proposition 4.4).
6. **Covariant Weber–Cartan 1-form identity `ι_X dX^♭ = (∇_X X)^♭ - (1/2) d|X|²`** on
   arbitrary curved Riemannian manifolds without flatness assumptions (Paper I, Lemma 4.6).
-/

namespace GeometricQMHD.TierB

/-- Axiomatic differential-geometric context on `(M, g, vol)` over localized scalars `S`
    and smooth time-dependent vector fields `V`. -/
structure RiemannianMHDContext (S : Type) (V : Type)
    [Field S] [CharZero S] [AddCommGroup V] [Module S V] where
  dtS   : S → S
  dir   : V → S → S
  divg  : V → S
  dtV   : V → V
  nabla : V → V → V
  lie   : V → V → V
  metric : V → V → S
  dFlat  : V → V → V → S
  -- Scalar time-derivative axioms
  dtS_add : ∀ (f h : S), dtS (f + h) = dtS f + dtS h
  dtS_mul : ∀ (f h : S), dtS (f * h) = dtS f * h + f * dtS h
  -- Directional derivative axioms
  dir_add_left  : ∀ (X Y : V) (f : S), dir (X + Y) f = dir X f + dir Y f
  dir_neg_left  : ∀ (X : V) (f : S), dir (-X) f = -dir X f
  dir_smul_left : ∀ (c : S) (X : V) (f : S), dir (c • X) f = c * dir X f
  dir_add_right : ∀ (X : V) (f h : S), dir X (f + h) = dir X f + dir X h
  dir_mul_right : ∀ (X : V) (f h : S), dir X (f * h) = dir X f * h + f * dir X h
  -- Divergence axioms
  divg_add  : ∀ (X Y : V), divg (X + Y) = divg X + divg Y
  divg_neg  : ∀ (X : V), divg (-X) = -divg X
  divg_smul : ∀ (c : S) (X : V), divg (c • X) = dir X c + c * divg X
  -- Vector time-derivative axioms
  dtV_add  : ∀ (X Y : V), dtV (X + Y) = dtV X + dtV Y
  dtV_smul : ∀ (c : S) (X : V), dtV (c • X) = dtS c • X + c • dtV X
  -- Levi-Civita covariant-derivative axioms
  nabla_add_left  : ∀ (X Y Z : V), nabla (X + Y) Z = nabla X Z + nabla Y Z
  nabla_neg_left  : ∀ (X Z : V), nabla (-X) Z = -nabla X Z
  nabla_smul_left : ∀ (c : S) (X Z : V), nabla (c • X) Z = c • nabla X Z
  nabla_add_right : ∀ (X Y Z : V), nabla X (Y + Z) = nabla X Y + nabla X Z
  nabla_smul_right : ∀ (c : S) (X Y : V), nabla X (c • Y) = dir X c • Y + c • nabla X Y
  torsion_free    : ∀ (X Y : V), nabla X Y - nabla Y X = lie X Y
  -- Riemannian metric & Palais exterior-derivative axioms
  metric_symm      : ∀ (X Y : V), metric X Y = metric Y X
  metric_add_right : ∀ (X Y Z : V), metric X (Y + Z) = metric X Y + metric X Z
  metric_neg_right : ∀ (X Y : V), metric X (-Y) = -metric X Y
  metric_compat    : ∀ (X Y Z : V), dir X (metric Y Z) = metric (nabla X Y) Z + metric Y (nabla X Z)
  palais_formula   : ∀ (W X Y : V),
    dFlat W X Y = dir X (metric W Y) - dir Y (metric W X) - metric W (lie X Y)

section Derivations

variable {S : Type} {V : Type} [Field S] [CharZero S] [AddCommGroup V] [Module S V]

/-- Scalar co-moving derivative `D_X f = ∂_t f + X(f)`. -/
def DScal (G : RiemannianMHDContext S V) (X : V) (f : S) : S :=
  G.dtS f + G.dir X f

/-- Vector co-moving derivative `D_X Y = ∂_t Y + ∇_X Y`. -/
def DVec (G : RiemannianMHDContext S V) (X Y : V) : V :=
  G.dtV Y + G.nabla X Y

/-- Mass-weighted divergence `div_m X = div X + X(ln ρ)` (Paper I, Proposition 3.1). -/
def divMass (G : RiemannianMHDContext S V) (ln_rho : S) (X : V) : S :=
  G.divg X + G.dir X ln_rho

/-! ### Helper lemmas for rational constant scalars `1, -1, 2, 3, 1/2` -/

lemma dir_sub_left (G : RiemannianMHDContext S V) (X Y : V) (f : S) :
    G.dir (X - Y) f = G.dir X f - G.dir Y f := by
  rw [sub_eq_add_neg, G.dir_add_left, G.dir_neg_left, ← sub_eq_add_neg]

lemma divg_sub (G : RiemannianMHDContext S V) (X Y : V) :
    G.divg (X - Y) = G.divg X - G.divg Y := by
  rw [sub_eq_add_neg, G.divg_add, G.divg_neg, ← sub_eq_add_neg]

lemma nabla_sub_left (G : RiemannianMHDContext S V) (X Y Z : V) :
    G.nabla (X - Y) Z = G.nabla X Z - G.nabla Y Z := by
  rw [sub_eq_add_neg, G.nabla_add_left, G.nabla_neg_left, ← sub_eq_add_neg]

lemma metric_sub_right (G : RiemannianMHDContext S V) (X Y Z : V) :
    G.metric X (Y - Z) = G.metric X Y - G.metric X Z := by
  rw [sub_eq_add_neg, G.metric_add_right, G.metric_neg_right, ← sub_eq_add_neg]

lemma dir_one (G : RiemannianMHDContext S V) (X : V) : G.dir X 1 = 0 := by
  have h : G.dir X (1 * 1) = G.dir X 1 * 1 + 1 * G.dir X 1 := G.dir_mul_right X 1 1
  have h1 : (1 : S) * 1 = 1 := one_mul 1
  rw [h1] at h
  linear_combination -h

lemma dir_two (G : RiemannianMHDContext S V) (X : V) : G.dir X 2 = 0 := by
  have h2 : (2 : S) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, G.dir_add_right, dir_one]
  ring

lemma dir_three (G : RiemannianMHDContext S V) (X : V) : G.dir X 3 = 0 := by
  have h3 : (3 : S) = 2 + 1 := by norm_num
  rw [h3, G.dir_add_right, dir_two, dir_one]
  ring

lemma dir_half (G : RiemannianMHDContext S V) (X : V) : G.dir X (1 / 2 : S) = 0 := by
  have hprod : (2 : S) * (1 / 2 : S) = 1 := by norm_num
  have h := G.dir_mul_right X 2 (1 / 2 : S)
  rw [hprod, dir_one, dir_two] at h
  have h2ne : (2 : S) ≠ 0 := by norm_num
  have hmul : (2 : S) * G.dir X (1 / 2 : S) = 0 := by
    calc (2 : S) * G.dir X (1 / 2 : S)
        = 0 * (1 / 2 : S) + 2 * G.dir X (1 / 2 : S) := by ring
      _ = 0 := h.symm
  rcases mul_eq_zero.mp hmul with h20 | hhalf
  · exact False.elim (h2ne h20)
  · exact hhalf

/-! ### 1. Solenoidal Constraint & Continuity (Paper I, Section 3) -/

/-- **Paper I, Eq. (17):** From magnetic flux closure `div B = 0` and `q = α B`
    (with `X(α) = α X(ln α)`), one obtains `div q = q(ln α)`. -/
theorem solenoidal_q_constraint (G : RiemannianMHDContext S V)
    (B q : V) (alpha ln_alpha : S)
    (hq : q = alpha • B)
    (hdivB : G.divg B = 0)
    (hln : ∀ X, G.dir X alpha = alpha * G.dir X ln_alpha) :
    G.divg q = G.dir q ln_alpha := by
  calc G.divg q
      = G.divg (alpha • B) := by rw [hq]
    _ = G.dir B alpha + alpha * G.divg B := G.divg_smul alpha B
    _ = alpha * G.dir B ln_alpha + alpha * 0 := by rw [hln B, hdivB]
    _ = alpha * G.dir B ln_alpha := by ring
    _ = G.dir (alpha • B) ln_alpha := (G.dir_smul_left alpha B ln_alpha).symm
    _ = G.dir q ln_alpha := by rw [← hq]

/-- **Paper I, Proposition 3.1 (Eq. 24):** Mass-form divergence reformulation of continuity:
    `D_s(ln ρ) = -div Q^s + s div_m q`. -/
theorem mass_divergence_continuity (G : RiemannianMHDContext S V)
    (u q : V) (s ln_rho : S)
    (hs_dir : ∀ X, G.dir X s = 0)
    (hmass : DScal G u ln_rho = -G.divg u) :
    DScal G (u + s • q) ln_rho =
    -G.divg (u + s • q) + s * divMass G ln_rho q := by
  unfold DScal at hmass ⊢
  unfold divMass
  rw [G.dir_add_left, G.dir_smul_left, G.divg_add, G.divg_smul, hs_dir q]
  have hdt : G.dtS ln_rho = -G.divg u - G.dir u ln_rho := by
    calc G.dtS ln_rho = (G.dtS ln_rho + G.dir u ln_rho) - G.dir u ln_rho := by ring
      _ = -G.divg u - G.dir u ln_rho := by rw [hmass]
  rw [hdt]
  ring

/-- **Paper I, Eq. (22) / VMSG24 Eq. (2.14) (Upper Sign `s = +1`):**
    `D_+(ln ρ) = -(1/2) div(3 Q^+ - Q^-) + ((Q^+ - Q^-)/2)(ln(ρα²))`. -/
theorem waveframe_continuity_plus (G : RiemannianMHDContext S V)
    (Qp Qm u q : V) (ln_rho ln_alpha chi : S)
    (hu : u = (1 / 2 : S) • (Qp + Qm))
    (hq : q = (1 / 2 : S) • (Qp - Qm))
    (hQp : Qp = u + q)
    (hchi : ∀ X, G.dir X chi = G.dir X ln_rho + 2 * G.dir X ln_alpha)
    (hsol : G.divg q = G.dir q ln_alpha)
    (hmass : DScal G u ln_rho = -G.divg u) :
    DScal G Qp ln_rho =
    -(1 / 2 : S) * G.divg ((3 : S) • Qp - Qm) + G.dir q chi := by
  unfold DScal at hmass ⊢
  have hdt : G.dtS ln_rho = -G.divg u - G.dir u ln_rho := by
    calc G.dtS ln_rho = (G.dtS ln_rho + G.dir u ln_rho) - G.dir u ln_rho := by ring
      _ = -G.divg u - G.dir u ln_rho := by rw [hmass]
  have hdiv_u : G.divg u = (1 / 2 : S) * (G.divg Qp + G.divg Qm) := by
    rw [hu, G.divg_smul, dir_half, G.divg_add]; ring
  have hdiv_q : G.divg q = (1 / 2 : S) * (G.divg Qp - G.divg Qm) := by
    rw [hq, G.divg_smul, dir_half, divg_sub]; ring
  have hdiv_3 : G.divg ((3 : S) • Qp - Qm) = 3 * G.divg Qp - G.divg Qm := by
    rw [divg_sub, G.divg_smul, dir_three]; ring
  have hdir_Qp : G.dir Qp ln_rho = G.dir u ln_rho + G.dir q ln_rho := by
    rw [hQp, G.dir_add_left]
  rw [hdiv_3, hdir_Qp, hdt, hchi q, ← hsol, hdiv_u, hdiv_q]
  ring

/-! ### 2. Torsion-Free Waveframe Advection & Rescaling Connection (Paper I, Lemmas 4.1 & 4.2) -/

/-- **Paper I, Lemma 4.1 (Eq. 25):** Torsion-freeness of `∇` implies that differentiating
    `Q^s = u + s q` along the *opposite* waveframe `Q^{-s} = u - s q` produces the Lie
    derivative `(∂_t + L_u)q`:
    `D_{-s} Q^s = D_u u - ∇_q q + s (∂_t q + [u, q])`. -/
theorem torsion_free_waveframe_advection (G : RiemannianMHDContext S V)
    (u q : V) (s : S)
    (hs2 : s * s = 1)
    (hs_dt : G.dtS s = 0)
    (hs_dir : ∀ X, G.dir X s = 0) :
    DVec G (u - s • q) (u + s • q) =
    DVec G u u - G.nabla q q + s • (G.dtV q + G.lie u q) := by
  unfold DVec
  rw [G.dtV_add, G.dtV_smul, hs_dt, zero_smul, zero_add]
  rw [nabla_sub_left, G.nabla_add_right, G.nabla_add_right]
  rw [G.nabla_smul_left, G.nabla_smul_left]
  rw [G.nabla_smul_right, G.nabla_smul_right, hs_dir u, hs_dir q]
  simp only [zero_smul, zero_add, smul_smul, hs2, one_smul]
  rw [← G.torsion_free u q, smul_add, smul_sub]
  abel

/-- **Paper I, Lemma 4.2 (Eq. 29):** Geometric origin of the `ln(ρα²) = 2 ln λ` shift:
    `D_{-s}(u + s λ V_A) - s (D_{-s} ln λ) q = D_{-s} u + (s λ) D_{-s} V_A`. -/
theorem leibniz_rescaling_connection (G : RiemannianMHDContext S V)
    (Qms u VA q : V) (s lam ln_lam : S)
    (hq : q = lam • VA)
    (hs_dt : G.dtS s = 0)
    (hs_dir : ∀ X, G.dir X s = 0)
    (hlam_dt : G.dtS lam = lam * G.dtS ln_lam)
    (hlam_dir : ∀ X, G.dir X lam = lam * G.dir X ln_lam) :
    DVec G Qms (u + s • q) - (s * DScal G Qms ln_lam) • q =
    DVec G Qms u + (s * lam) • DVec G Qms VA := by
  have hsq : s • q = (s * lam) • VA := by rw [hq, mul_smul]
  have hdt_slam : G.dtS (s * lam) = s * lam * G.dtS ln_lam := by
    rw [G.dtS_mul, hs_dt, hlam_dt]; ring
  have hdir_slam : G.dir Qms (s * lam) = s * lam * G.dir Qms ln_lam := by
    rw [G.dir_mul_right, hs_dir Qms, hlam_dir Qms]; ring
  unfold DVec DScal
  rw [hsq, G.dtV_add, G.dtV_smul, G.nabla_add_right, G.nabla_smul_right]
  rw [hdt_slam, hdir_slam, hq, smul_smul, smul_add]
  have hcoef : (s * (G.dtS ln_lam + G.dir Qms ln_lam) * lam) =
      s * lam * G.dtS ln_lam + s * lam * G.dir Qms ln_lam := by ring
  rw [hcoef, add_smul]
  abel

/-! ### 3. Exact Equivalence with VMSG24 Eq. (2.26) (Paper I, Proposition 4.4) -/

/-- **Paper I, Proposition 4.4 (Eq. 34):** Exact algebraic equivalence between the final two
    terms of the compact geometric waveframe evolution equation `-(s q / 2) div u + (q / 2) q(ln ρ)`
    and the printed divergence/gradient terms of VMSG24 Eq. (2.26) modulo `div q = q(ln α)`,
    verified simultaneously for both `s = +1` and `s = -1`. -/
theorem exact_equivalence_VMSG24_eq226 (G : RiemannianMHDContext S V)
    (Qp Qm u q : V) (ln_rho ln_alpha chi : S)
    (hu : u = (1 / 2 : S) • (Qp + Qm))
    (hq : q = (1 / 2 : S) • (Qp - Qm))
    (hchi : G.dir q chi = G.dir q ln_rho + 2 * G.dir q ln_alpha)
    (hsol : G.divg q = G.dir q ln_alpha) :
    -- Upper sign (s = +1):
    (-(1 / 2 : S) * G.divg u) • q + ((1 / 2 : S) * G.dir q ln_rho) • q =
      (-(1 / 8 : S) * G.divg ((3 : S) • Qp - Qm)) • (Qp - Qm) +
      ((1 / 4 : S) * G.dir q chi) • (Qp - Qm)
    ∧
    -- Lower sign (s = -1):
    ((1 / 2 : S) * G.divg u) • q + ((1 / 2 : S) * G.dir q ln_rho) • q =
      ((1 / 8 : S) * G.divg ((3 : S) • Qm - Qp)) • (Qp - Qm) +
      ((1 / 4 : S) * G.dir q chi) • (Qp - Qm) := by
  have hdiv_u : G.divg u = (1 / 2 : S) * (G.divg Qp + G.divg Qm) := by
    rw [hu, G.divg_smul, dir_half, G.divg_add]; ring
  have hdiv_q : G.divg q = (1 / 2 : S) * (G.divg Qp - G.divg Qm) := by
    rw [hq, G.divg_smul, dir_half, divg_sub]; ring
  have hln_rho : G.dir q ln_rho = G.dir q chi - (G.divg Qp - G.divg Qm) := by
    have h1 : G.dir q ln_rho = G.dir q chi - 2 * G.divg q := by
      rw [hchi, ← hsol]; ring
    rw [h1, hdiv_q]; ring
  have hdiv_3p : G.divg ((3 : S) • Qp - Qm) = 3 * G.divg Qp - G.divg Qm := by
    rw [divg_sub, G.divg_smul, dir_three]; ring
  have hdiv_3m : G.divg ((3 : S) • Qm - Qp) = 3 * G.divg Qm - G.divg Qp := by
    rw [divg_sub, G.divg_smul, dir_three]; ring
  have smul_q : ∀ c : S, c • q = (c * (1 / 2 : S)) • (Qp - Qm) := fun c => by
    rw [hq, smul_smul]
  constructor
  · rw [← add_smul, smul_q, ← add_smul]
    congr 1
    rw [hdiv_u, hln_rho, hdiv_3p]
    ring
  · rw [← add_smul, smul_q, ← add_smul]
    congr 1
    rw [hdiv_u, hln_rho, hdiv_3m]
    ring

/-! ### 4. Covariant Weber–Cartan Identity on Curved Manifolds (Paper I, Lemma 4.6) -/

/-- **Paper I, Lemma 4.6 (Eq. 35):** On *any* Riemannian manifold `(M, g)` (without any
    flatness/Euclidean restriction), `d(X^♭)(X, Y) = g(∇_X X, Y) - (1/2) Y(g(X, X))`. -/
theorem weber_cartan_identity (G : RiemannianMHDContext S V) (X Y : V) :
    G.dFlat X X Y =
    G.metric (G.nabla X X) Y - (1 / 2 : S) * G.dir Y (G.metric X X) := by
  have h1 := G.palais_formula X X Y
  have h2 := G.metric_compat X X Y
  have h3 := G.metric_compat Y X X
  have hsym : G.metric (G.nabla Y X) X = G.metric X (G.nabla Y X) :=
    G.metric_symm (G.nabla Y X) X
  have hlie : G.metric X (G.lie X Y) =
      G.metric X (G.nabla X Y) - G.metric X (G.nabla Y X) := by
    rw [← G.torsion_free X Y, metric_sub_right]
  rw [h1, h2, h3, hsym, hlie]
  ring

end Derivations

end GeometricQMHD.TierB
