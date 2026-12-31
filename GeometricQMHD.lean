import GeometricQMHD.TierA_SpectralAndResonance
import GeometricQMHD.TierB_NonlinearAlgebra

/-!
# Geometric Waveframe (Q) Magnetohydrodynamics — Lean 4 Formalization

Root entry point importing both verification tiers and auditing the axiomatic
dependencies of every main theorem via `#print axioms`:
* `GeometricQMHD.TierA_SpectralAndResonance`: Unconditional `mathlib4` proofs of the
  energy-self-adjoint MHD principal symbol, Alfvén and 6-mode spectral projectors,
  Elsässer normalization selection (`λ = 1`), universal chiral equipartition
  (`|v|² = |h|² + r²`, `r_A ≥ 1`), and the Convex-Hull Three-Wave Resonance Theorem
  via the Intermediate Value Theorem.
* `GeometricQMHD.TierB_NonlinearAlgebra`: Coordinate-free axiomatization of smooth
  vector/scalar calculus on `(M, g, vol)` verifying the solenoidal `Q`-constraint,
  waveframe continuity Eq. (2.14), torsion-free waveframe advection, the `ln(ρα²)`
  Leibniz rescaling identity, exact equivalence with Eq. (2.26) of Van Doorsselaere
  et al. (2024), and the Weber–Cartan 1-form identity on curved Riemannian manifolds.

All theorems depend solely on Lean 4's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom `axiom`s.
-/

-- Axiom audit for Tier A theorems (15 theorems)
#print axioms GeometricQMHD.TierA.symbolA_self_adjoint
#print axioms GeometricQMHD.TierA.symbolA0_image_solenoidal
#print axioms GeometricQMHD.TierA.symbolA_preserves_solenoidal
#print axioms GeometricQMHD.TierA.symbolA_longitudinal_kernel
#print axioms GeometricQMHD.TierA.projApar_idem
#print axioms GeometricQMHD.TierA.projAanti_idem
#print axioms GeometricQMHD.TierA.projApar_projAanti_orthog
#print axioms GeometricQMHD.TierA.symbolA_projApar_eigen
#print axioms GeometricQMHD.TierA.symbolA_projAanti_eigen
#print axioms GeometricQMHD.TierA.alfven_block_in_Q_basis
#print axioms GeometricQMHD.TierA.elsasser_normalization_unique
#print axioms GeometricQMHD.TierA.chiral_equipartition
#print axioms GeometricQMHD.TierA.modal_alfven_ratio_ge_one
#print axioms GeometricQMHD.TierA.magnetosonic_eigenvector_and_identities
#print axioms GeometricQMHD.TierA.waveframe_transition_anomalous
#print axioms GeometricQMHD.TierA.kink_speed_sq_in_continuum
#print axioms GeometricQMHD.TierA.convex_hull_three_wave_resonance
#print axioms GeometricQMHD.TierA.uniturbulence_detuning_jump

-- Axiom audit for Tier B theorems (7 theorems)
#print axioms GeometricQMHD.TierB.solenoidal_q_constraint
#print axioms GeometricQMHD.TierB.mass_divergence_continuity
#print axioms GeometricQMHD.TierB.waveframe_continuity_plus
#print axioms GeometricQMHD.TierB.torsion_free_waveframe_advection
#print axioms GeometricQMHD.TierB.leibniz_rescaling_connection
#print axioms GeometricQMHD.TierB.exact_equivalence_VMSG24_eq226
#print axioms GeometricQMHD.TierB.weber_cartan_identity
