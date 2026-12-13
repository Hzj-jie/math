/-
Problem: Demidovich Problem 4158 (PDF p. 313 / book p. 301 — Multivariable Calculus)
Find the Newtonian gravitational force (X, Y, Z) exerted by the homogeneous ball
  V(R) : ξ² + η² + ζ² ≤ R²   (R > 0)
of total mass M (constant density ρ₀ = 3M / (4π R³)) on a point mass m at P(0, 0, a) (a ∈ ℝ),
with gravitational constant G:
  X = G m ρ₀ ∭_V (ξ / (ξ² + η² + (ζ - a)²)^(3/2)) dξ dη dζ = 0
  Y = G m ρ₀ ∭_V (η / (ξ² + η² + (ζ - a)²)^(3/2)) dξ dη dζ = 0
  Z = G m ρ₀ ∭_V ((ζ - a) / (ξ² + η² + (ζ - a)²)^(3/2)) dξ dη dζ
    = - G m M a / R³      (|a| ≤ R)
    = - G m M a / |a|³    (|a| > R), i.e., -G m M / a² (a > R) and G m M / a² (a < -R).

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4158 — Gravitational Attraction of a Homogeneous Ball on a Point Mass

Formalization of the gravitational attraction force `(X, Y, Z)` of a homogeneous ball
`V(R) : ξ² + η² + ζ² ≤ R²` (`R > 0`, density `ρ₀ = 3 * M / (4 * π * R ^ 3)`) acting on a mass `m`
at an axial point `P = (0, 0, a)` via:
1. Cylindrical slicing `((ξ, η), ζ)` and 2D polar coordinates in `ℝ≥0∞`
   (`lintegral_comp_polarCoord_symm`), establishing `IntegrableOn` for all three components
   including interior points `|a| ≤ R`.
2. Measure-preserving coordinate reflections (`ξ ↦ -ξ`, `η ↦ -η`) giving `X = 0` and `Y = 0`.
3. Cylindrical Bochner Fubini (`ζ`-integral first via FTC, then `s = √(R² - ϱ²)` substitution via
   `integral_deriv_smul_comp_of_deriv_nonpos`, then integration by parts on `[-R, R]`) giving `Z`.
4. Both Euclidean (`EuclideanSpace ℝ (Fin 3)`) and Cartesian (`ℝ × ℝ × ℝ`) forms.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set
open scoped ENNReal

namespace Problem4158

/-! ### Coordinate Equivalences and Domain Sets -/

private noncomputable def eucToSlice : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

private noncomputable def eucToDiskZ : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ :=
  eucToSlice.trans MeasurableEquiv.prodComm

private noncomputable def sliceToCart : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc

private noncomputable def cartToEuc : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  sliceToCart.symm.trans eucToSlice.symm

private lemma mp_eucToSlice : MeasurePreserving eucToSlice volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

private lemma mp_eucToDiskZ : MeasurePreserving eucToDiskZ volume volume :=
  Measure.measurePreserving_swap.comp mp_eucToSlice

private lemma mp_sliceToCart : MeasurePreserving sliceToCart volume volume :=
  volume_preserving_prodAssoc.comp Measure.measurePreserving_swap

private lemma mp_cartToEuc : MeasurePreserving cartToEuc volume volume :=
  mp_eucToSlice.symm.comp mp_sliceToCart.symm

private lemma eucToSlice_apply (v : EuclideanSpace ℝ (Fin 3)) :
    eucToSlice v = (v 2, (v 0, v 1)) := by
  simp only [eucToSlice, Fin.isValue]
  ext <;> rfl

private lemma eucToDiskZ_apply (v : EuclideanSpace ℝ (Fin 3)) :
    eucToDiskZ v = ((v 0, v 1), v 2) := by
  change (eucToSlice v).swap = ((v 0, v 1), v 2)
  rw [eucToSlice_apply]
  rfl

private lemma eucToDiskZ_symm_coords (x y z : ℝ) :
    eucToDiskZ.symm ((x, y), z) 0 = x ∧
      eucToDiskZ.symm ((x, y), z) 1 = y ∧
      eucToDiskZ.symm ((x, y), z) 2 = z := by
  have h := eucToDiskZ_apply (eucToDiskZ.symm ((x, y), z))
  rw [eucToDiskZ.apply_symm_apply] at h
  rcases Prod.ext_iff.mp h with ⟨hxy, hz⟩
  rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
  exact ⟨hx.symm, hy.symm, hz.symm⟩

private lemma cartToEuc_coords (x y z : ℝ) :
    cartToEuc (x, y, z) 0 = x ∧
      cartToEuc (x, y, z) 1 = y ∧
      cartToEuc (x, y, z) 2 = z := by
  have h : cartToEuc (x, y, z) = eucToDiskZ.symm ((x, y), z) := rfl
  rw [h]
  exact eucToDiskZ_symm_coords x y z

private lemma norm_sq_euc (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_euc (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [← norm_sq_euc v, Real.sqrt_sq (norm_nonneg v)]

private lemma norm_sub_euc (v w : EuclideanSpace ℝ (Fin 3)) :
    ‖v - w‖ = Real.sqrt ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2) := by
  rw [norm_euc (v - w)]
  rfl

private def disk (R : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}

private lemma measurableSet_disk (R : ℝ) : MeasurableSet (disk R) :=
  (isClosed_le (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
    continuous_const).measurableSet

private noncomputable def zMax (R : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (R ^ 2 - (q.1 ^ 2 + q.2 ^ 2))

private def ballDiskZ (R : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ disk R ∧ p.2 ∈ Set.Icc (-zMax R p.1) (zMax R p.1)}

private lemma measurableSet_ballDiskZ (R : ℝ) : MeasurableSet (ballDiskZ R) := by
  have h1 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1 ∈ disk R} :=
    (measurableSet_disk R).preimage measurable_fst
  have h2 : MeasurableSet {p : (ℝ × ℝ) × ℝ | -zMax R p.1 ≤ p.2} :=
    (isClosed_le
      (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => -Real.sqrt (R ^ 2 - (p.1.1 ^ 2 + p.1.2 ^ 2)))
      continuous_snd).measurableSet
  have h3 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ≤ zMax R p.1} :=
    (isClosed_le continuous_snd
      (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
        Real.sqrt (R ^ 2 - (p.1.1 ^ 2 + p.1.2 ^ 2)))).measurableSet
  exact h1.inter (h2.inter h3)

private lemma eucToDiskZ_symm_preimage_ball {R : ℝ} (hR : 0 < R) :
    eucToDiskZ.symm ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R = ballDiskZ R := by
  ext ⟨⟨ξ, η⟩, ζ⟩
  rcases eucToDiskZ_symm_coords ξ η ζ with ⟨h0, h1, h2⟩
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ballDiskZ, disk,
    Set.mem_ofPred_eq, Set.mem_Icc]
  have hnorm : ‖eucToDiskZ.symm ((ξ, η), ζ)‖ ≤ R ↔ ξ ^ 2 + η ^ 2 + ζ ^ 2 ≤ R ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sq_euc, h0, h1, h2]
  rw [hnorm]
  constructor
  · intro h
    have hq : ξ ^ 2 + η ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ζ]
    have hs : 0 ≤ zMax R (ξ, η) := Real.sqrt_nonneg _
    have hs2 : zMax R (ξ, η) ^ 2 = R ^ 2 - (ξ ^ 2 + η ^ 2) :=
      Real.sq_sqrt (sub_nonneg.mpr hq)
    have hζ2 : ζ ^ 2 ≤ zMax R (ξ, η) ^ 2 := by linarith
    have habs : |ζ| ≤ zMax R (ξ, η) := by
      rw [← abs_of_nonneg hs]
      exact sq_le_sq.mp hζ2
    exact ⟨hq, abs_le.mp habs⟩
  · rintro ⟨hq, hlo, hhi⟩
    have hs2 : zMax R (ξ, η) ^ 2 = R ^ 2 - (ξ ^ 2 + η ^ 2) :=
      Real.sq_sqrt (sub_nonneg.mpr hq)
    have habs : |ζ| ≤ zMax R (ξ, η) := abs_le.mpr ⟨hlo, hhi⟩
    have hζ2 : ζ ^ 2 ≤ zMax R (ξ, η) ^ 2 := by
      rw [← sq_abs ζ]
      exact sq_le_sq₀ (abs_nonneg ζ) (Real.sqrt_nonneg _) |>.mpr habs
    linarith

/-! ### Step 1: Absolute Integrability (`IntegrableOn`) for `X`, `Y`, `Z` -/

private lemma integral_inv_r_pow_three_half_linear_le {ϱ : ℝ} (hϱ : 0 < ϱ) (a A B : ℝ)
    (hAB : A ≤ B) :
    (∫⁻ ζ in Set.Icc A B,
        ENNReal.ofReal (ϱ / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3)) ≤
      ENNReal.ofReal (2 / ϱ) := by
  let f : ℝ → ℝ := fun ζ => ϱ / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3
  let G : ℝ → ℝ := fun ζ => (ζ - a) / (ϱ * Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2))
  have hcont : Continuous f := by
    refine continuous_const.div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv : ∀ ζ ∈ Set.uIcc A B, HasDerivAt G (f ζ) ζ := by
    intro ζ _
    have hw_pos : 0 < ϱ ^ 2 + (ζ - a) ^ 2 := by positivity
    have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) := Real.sqrt_pos.mpr hw_pos
    have hs2 : Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) ^ 2 = ϱ ^ 2 + (ζ - a) ^ 2 :=
      Real.sq_sqrt hw_pos.le
    have hu : HasDerivAt (fun t : ℝ => t - a) 1 ζ := (hasDerivAt_id ζ).sub_const a
    have hw : HasDerivAt (fun t : ℝ => ϱ ^ 2 + (t - a) ^ 2) (2 * (ζ - a)) ζ := by
      have hsq : HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (ζ - a)) ζ := by
        convert hu.pow 2 using 1
        ring
      simpa using (hasDerivAt_const ζ (ϱ ^ 2)).fun_add hsq
    have hs : HasDerivAt (fun t : ℝ => Real.sqrt (ϱ ^ 2 + (t - a) ^ 2))
        (2 * (ζ - a) / (2 * Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2))) ζ := hw.sqrt hw_pos.ne'
    have hden : HasDerivAt (fun t : ℝ => ϱ * Real.sqrt (ϱ ^ 2 + (t - a) ^ 2))
        (ϱ * (2 * (ζ - a) / (2 * Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)))) ζ := hs.const_mul ϱ
    have hdiv := hu.div hden (mul_pos hϱ hs_pos).ne'
    refine hdiv.congr_deriv ?_
    dsimp only [f]
    have hpow3 : Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) ^ 3 =
        Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) ^ 2 * Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) := by ring
    rw [hpow3]
    field_simp [hϱ.ne', hs_pos.ne']
    linarith [hs2]
  have hG_bound : ∀ ζ : ℝ, |G ζ| ≤ 1 / ϱ := by
    intro ζ
    have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hle : |ζ - a| ≤ Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs (ζ - a)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ϱ])
    dsimp only [G]
    rw [abs_div, abs_of_pos (mul_pos hϱ hs_pos), div_le_div_iff₀ (mul_pos hϱ hs_pos) hϱ]
    calc
      |ζ - a| * ϱ ≤ Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) * ϱ := by gcongr
      _ = 1 * (ϱ * Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) := by ring
  have hint_eq : ∫ ζ in Set.Icc A B, f ζ = G B - G A := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable A B)]
  have hle_two : ∫ ζ in Set.Icc A B, f ζ ≤ 2 / ϱ := by
    rw [hint_eq]
    have h1 : G B ≤ 1 / ϱ := (abs_le.mp (hG_bound B)).2
    have h2 : -(1 / ϱ) ≤ G A := (abs_le.mp (hG_bound A)).1
    calc
      G B - G A ≤ 1 / ϱ + 1 / ϱ := by linarith
      _ = 2 / ϱ := by ring
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc A B)] f := ae_of_all _ (fun ζ => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hf_nn]
  exact ENNReal.ofReal_le_ofReal hle_two

private lemma hasDerivAt_inv_sqrt_quad (ϱ a ζ : ℝ) (hϱ : 0 < ϱ) :
    HasDerivAt (fun t : ℝ => -(1 / Real.sqrt (ϱ ^ 2 + (t - a) ^ 2)))
      ((ζ - a) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3) ζ := by
  have hw_pos : 0 < ϱ ^ 2 + (ζ - a) ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) := Real.sqrt_pos.mpr hw_pos
  have hs2 : Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) ^ 2 = ϱ ^ 2 + (ζ - a) ^ 2 :=
    Real.sq_sqrt hw_pos.le
  have hu : HasDerivAt (fun t : ℝ => t - a) 1 ζ := (hasDerivAt_id ζ).sub_const a
  have hw : HasDerivAt (fun t : ℝ => ϱ ^ 2 + (t - a) ^ 2) (2 * (ζ - a)) ζ := by
    have hsq : HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (ζ - a)) ζ := by
      convert hu.pow 2 using 1
      ring
    simpa using (hasDerivAt_const ζ (ϱ ^ 2)).fun_add hsq
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (ϱ ^ 2 + (t - a) ^ 2))
      (2 * (ζ - a) / (2 * Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2))) ζ := hw.sqrt hw_pos.ne'
  have hinv := (hasDerivAt_const ζ (-1 : ℝ)).fun_div hs hs_pos.ne'
  have hpow3 : Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) ^ 3 =
      Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) ^ 2 * Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2) := by ring
  simpa only [neg_div] using hinv.congr_deriv (by rw [hpow3]; field_simp [hs_pos.ne']; ring)

private lemma integral_abs_sub_inv_r_pow_three_half_le {ϱ s : ℝ} (hϱ : 0 < ϱ) (hs : 0 ≤ s)
    (a : ℝ) :
    (∫⁻ ζ in Set.Icc (-s) s,
        ENNReal.ofReal (|ζ - a| / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3)) ≤
      ENNReal.ofReal (2 / ϱ) := by
  let K : ℝ := s + |a|
  have hK : 0 ≤ K := by positivity
  have hsub : Set.Icc (-s) s ⊆ Set.Icc (a - K) (a + K) := by
    intro ζ hζ
    refine ⟨?_, ?_⟩
    · linarith [hζ.1, le_abs_self a]
    · linarith [hζ.2, neg_le_abs a]
  let f : ℝ → ℝ := fun ζ => |ζ - a| / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3
  have hcont : Continuous f := by
    refine (by fun_prop : Continuous fun ζ : ℝ => |ζ - a|).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  let Fpos : ℝ → ℝ := fun ζ => -(1 / Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2))
  let Fneg : ℝ → ℝ := fun ζ => 1 / Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)
  have hleft_congr : Set.EqOn f (fun ζ => (a - ζ) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3)
      (Set.uIcc (a - K) a) := by
    intro ζ hζ
    rw [Set.uIcc_of_le (by linarith)] at hζ
    dsimp only [f]
    rw [abs_of_nonpos (by linarith [hζ.2])]
    ring
  have hright_congr : Set.EqOn f (fun ζ => (ζ - a) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3)
      (Set.uIcc a (a + K)) := by
    intro ζ hζ
    rw [Set.uIcc_of_le (by linarith)] at hζ
    dsimp only [f]
    rw [abs_of_nonneg (by linarith [hζ.1])]
  have hcont_left : Continuous fun ζ => (a - ζ) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3 := by
    refine (continuous_const.sub continuous_id).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_right : Continuous fun ζ => (ζ - a) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3 := by
    refine (continuous_id.sub continuous_const).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv_left : ∀ ζ ∈ Set.uIcc (a - K) a,
      HasDerivAt Fneg ((a - ζ) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3) ζ := by
    intro ζ _
    have h : HasDerivAt Fneg (-((ζ - a) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3)) ζ := by
      simpa only [neg_neg] using (hasDerivAt_inv_sqrt_quad ϱ a ζ hϱ).fun_neg
    refine h.congr_deriv ?_
    ring
  have hderiv_right : ∀ ζ ∈ Set.uIcc a (a + K),
      HasDerivAt Fpos ((ζ - a) / (Real.sqrt (ϱ ^ 2 + (ζ - a) ^ 2)) ^ 3) ζ :=
    fun ζ _ => hasDerivAt_inv_sqrt_quad ϱ a ζ hϱ
  have hval_left : ∫ ζ in (a - K)..a, f ζ = 1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) := by
    rw [intervalIntegral.integral_congr hleft_congr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_left
        (hcont_left.intervalIntegrable (a - K) a)]
    dsimp only [Fneg]
    simp only [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hϱ.le,
      show a - K - a = -K by ring, neg_sq]
  have hval_right : ∫ ζ in a..(a + K), f ζ = 1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) := by
    rw [intervalIntegral.integral_congr hright_congr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_right
        (hcont_right.intervalIntegrable a (a + K))]
    dsimp only [Fpos]
    simp only [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hϱ.le,
      show a + K - a = K by ring]
    ring
  have hIcc_le : ∫ ζ in Set.Icc (a - K) (a + K), f ζ ≤ 2 / ϱ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (a - K) a) (hcont.intervalIntegrable a (a + K)),
      hval_left, hval_right]
    have hpos : 0 ≤ 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) := by positivity
    calc
      1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) + (1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2))
          ≤ 1 / ϱ + 1 / ϱ := by linarith
      _ = 2 / ϱ := by ring
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (a - K) (a + K))] f :=
    ae_of_all _ (fun _ => by positivity)
  calc
    (∫⁻ ζ in Set.Icc (-s) s, ENNReal.ofReal (f ζ))
        ≤ ∫⁻ ζ in Set.Icc (a - K) (a + K), ENNReal.ofReal (f ζ) :=
          MeasureTheory.lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = ENNReal.ofReal (∫ ζ in Set.Icc (a - K) (a + K), f ζ) :=
          (ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hf_nn).symm
    _ ≤ ENNReal.ofReal (2 / ϱ) := ENNReal.ofReal_le_ofReal hIcc_le

private lemma integrableOn_ball_of_slice_bound {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_meas : Measurable f)
    (hbound : ∀ ⦃q : ℝ × ℝ⦄, q ∈ disk R → 0 < q.1 ^ 2 + q.2 ^ 2 →
      (∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q), ENNReal.ofReal ‖f (eucToDiskZ.symm (q, ζ))‖) ≤
        ENNReal.ofReal (2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) :
    IntegrableOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := by
  refine ⟨hf_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  let g : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ‖f (eucToDiskZ.symm p)‖
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (hf_meas.comp eucToDiskZ.symm.measurable).norm
  let I : ℝ × ℝ → ℝ≥0∞ := fun q =>
    (disk R).indicator (fun q => ∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q), g (q, ζ)) q
  let B_pol : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hB_meas : MeasurableSet B_pol := measurableSet_Ioc.prod measurableSet_Ioo
  have hB_sub : B_pol ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
  have hpre := eucToDiskZ_symm_preimage_ball hR
  have hS_meas : MeasurableSet (ballDiskZ R) := measurableSet_ballDiskZ R
  have hslice : (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ENNReal.ofReal ‖f v‖) =
      ∫⁻ q : ℝ × ℝ, I q := by
    calc
      (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ENNReal.ofReal ‖f v‖)
          = ∫⁻ p in ballDiskZ R, g p := by
            rw [← mp_eucToDiskZ.symm.setLIntegral_comp_preimage_emb
              eucToDiskZ.symm.measurableEmbedding _ (Metric.closedBall 0 R), hpre]
      _ = ∫⁻ p, (ballDiskZ R).indicator g p := (lintegral_indicator hS_meas _).symm
      _ = ∫⁻ q, ∫⁻ ζ, (ballDiskZ R).indicator g (q, ζ) :=
            lintegral_prod _ (hg_meas.indicator hS_meas).aemeasurable
      _ = ∫⁻ q : ℝ × ℝ, I q := by
            refine lintegral_congr (fun q => ?_)
            by_cases hq : q ∈ disk R
            · rw [show I q = ∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q), g (q, ζ) by
                dsimp only [I]; rw [Set.indicator_of_mem hq]]
              rw [← lintegral_indicator measurableSet_Icc _]
              refine lintegral_congr (fun ζ => ?_)
              by_cases hζ : ζ ∈ Set.Icc (-zMax R q) (zMax R q)
              · have hp : (q, ζ) ∈ ballDiskZ R := ⟨hq, hζ⟩
                rw [Set.indicator_of_mem hp, Set.indicator_of_mem hζ]
              · have hp : (q, ζ) ∉ ballDiskZ R := fun h => hζ (Set.mem_ofPred_eq.mp h).2
                rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hζ]
            · rw [show I q = 0 by dsimp only [I]; rw [Set.indicator_of_notMem hq]]
              have hzero : (fun ζ : ℝ => (ballDiskZ R).indicator g (q, ζ)) = fun _ => 0 := by
                ext ζ
                exact Set.indicator_of_notMem (fun h => hq (Set.mem_ofPred_eq.mp h).1) _
              rw [hzero, lintegral_zero]
  have hpol_le : (∫⁻ q : ℝ × ℝ, I q) ≤
      ∫⁻ p in B_pol, ENNReal.ofReal 2 := by
    rw [← lintegral_comp_polarCoord_symm I]
    calc
      (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • I (polarCoord.symm p))
          ≤ ∫⁻ p in polarCoord.target, B_pol.indicator (fun _ => ENNReal.ofReal 2) p := by
            refine setLIntegral_mono_ae' polarCoord.open_target.measurableSet (ae_of_all _ ?_)
            rintro ⟨ϱ, φ⟩ hp
            rw [polarCoord_target, Set.mem_prod] at hp
            have hϱ_pos : 0 < ϱ := hp.1
            have hsq : (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 = ϱ ^ 2 := by
              calc
                (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 =
                    ϱ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
                _ = ϱ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hmem_iff : polarCoord.symm (ϱ, φ) ∈ disk R ↔ (ϱ, φ) ∈ B_pol := by
              simp only [disk, B_pol, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod,
                Set.mem_Ioc, hϱ_pos, true_and, hp.2, and_true, hsq]
              rw [sq_le_sq₀ hϱ_pos.le hR.le]
            by_cases hmem : (ϱ, φ) ∈ B_pol
            · have hmemD : polarCoord.symm (ϱ, φ) ∈ disk R := hmem_iff.mpr hmem
              have hq_pos : 0 < (polarCoord.symm (ϱ, φ)).1 ^ 2 +
                  (polarCoord.symm (ϱ, φ)).2 ^ 2 := by
                rw [polarCoord_symm_apply]
                dsimp only
                rw [hsq]
                exact sq_pos_of_pos hϱ_pos
              rw [Set.indicator_of_mem hmem]
              dsimp only [I]
              rw [Set.indicator_of_mem hmemD, smul_eq_mul]
              have hb := hbound hmemD hq_pos
              have hrt : Real.sqrt ((polarCoord.symm (ϱ, φ)).1 ^ 2 +
                  (polarCoord.symm (ϱ, φ)).2 ^ 2) = ϱ := by
                rw [polarCoord_symm_apply]
                dsimp only
                rw [hsq, Real.sqrt_sq hϱ_pos.le]
              rw [hrt] at hb
              calc
                ENNReal.ofReal ϱ * ∫⁻ ζ in Set.Icc (-zMax R (polarCoord.symm (ϱ, φ)))
                    (zMax R (polarCoord.symm (ϱ, φ))), g (polarCoord.symm (ϱ, φ), ζ)
                    ≤ ENNReal.ofReal ϱ * ENNReal.ofReal (2 / ϱ) :=
                      mul_le_mul_right hb _
                _ = ENNReal.ofReal (ϱ * (2 / ϱ)) := (ENNReal.ofReal_mul hϱ_pos.le).symm
                _ = ENNReal.ofReal 2 := by rw [mul_div_cancel₀ 2 hϱ_pos.ne']
            · have hnotD : polarCoord.symm (ϱ, φ) ∉ disk R := fun h => hmem (hmem_iff.mp h)
              rw [Set.indicator_of_notMem hmem]
              dsimp only [I]
              rw [Set.indicator_of_notMem hnotD, smul_zero]
      _ = ∫⁻ p in B_pol ∩ polarCoord.target, ENNReal.ofReal 2 :=
            setLIntegral_indicator hB_meas _
      _ = ∫⁻ p in B_pol, ENNReal.ofReal 2 := by rw [Set.inter_eq_left.mpr hB_sub]
  have hfin : (∫⁻ p in B_pol, ENNReal.ofReal 2) < ⊤ := by
    have hvol : (∫⁻ p in B_pol, ENNReal.ofReal 2) = ENNReal.ofReal 2 * volume B_pol :=
      setLIntegral_const B_pol (ENNReal.ofReal 2)
    rw [hvol]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    dsimp only [B_pol]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo, sub_zero,
      sub_neg_eq_add, ← two_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [hslice]
  exact hpol_le.trans_lt hfin

private lemma dist_eucToDiskZ {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0)
    (q : ℝ × ℝ) (ζ : ℝ) :
    ‖eucToDiskZ.symm (q, ζ) - P‖ = Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - P 2) ^ 2) := by
  rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨h0, h1, h2⟩
  rw [norm_sub_euc, h0, h1, h2, hP0, hP1, sub_zero, sub_zero]

private lemma integrableOn_force_xy_helper {R : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) (k : Fin 2) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc / ‖v - P‖ ^ 3)
      (Metric.closedBall 0 R) := by
  have hf_meas : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc / ‖v - P‖ ^ 3 := by
    have hcoord : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc :=
      (EuclideanSpace.proj k.castSucc).continuous.measurable
    exact hcoord.div ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 3).measurable
  refine integrableOn_ball_of_slice_bound hR hf_meas (fun q _ hq_pos => ?_)
  let ϱ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hϱ : 0 < ϱ := Real.sqrt_pos.mpr hq_pos
  have hϱ_sq : ϱ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq_pos.le
  have hcoord_le : ∀ ζ : ℝ,
      ‖eucToDiskZ.symm (q, ζ) k.castSucc‖ ≤ ϱ := by
    intro ζ
    rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨h0, h1, _⟩
    fin_cases k
    · change ‖eucToDiskZ.symm (q, ζ) 0‖ ≤ ϱ
      rw [h0, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs q.1]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg q.2))
    · change ‖eucToDiskZ.symm (q, ζ) 1‖ ≤ ϱ
      rw [h1, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs q.2]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg q.1))
  have hs_nn : -zMax R q ≤ zMax R q := by
    linarith [show 0 ≤ zMax R q from Real.sqrt_nonneg _]
  calc
    (∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
        ENNReal.ofReal ‖eucToDiskZ.symm (q, ζ) k.castSucc / ‖eucToDiskZ.symm (q, ζ) - P‖ ^ 3‖)
        ≤ ∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
            ENNReal.ofReal (ϱ / (Real.sqrt (ϱ ^ 2 + (ζ - P 2) ^ 2)) ^ 3) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ (fun ζ _ => ?_))
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_div, norm_pow, norm_norm, dist_eucToDiskZ hP0 hP1 q ζ, hϱ_sq]
          exact div_le_div_of_nonneg_right (hcoord_le ζ) (pow_nonneg (Real.sqrt_nonneg _) 3)
    _ ≤ ENNReal.ofReal (2 / ϱ) :=
          integral_inv_r_pow_three_half_linear_le hϱ (P 2) (-zMax R q) (zMax R q) hs_nn

private lemma integrableOn_force_z_helper {R : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      (Metric.closedBall 0 R) := by
  have hcoord : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v 2 - P 2 :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.sub continuous_const).measurable
  have hf_meas : Measurable fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3 :=
    hcoord.div ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 3).measurable
  refine integrableOn_ball_of_slice_bound hR hf_meas (fun q _ hq_pos => ?_)
  let ϱ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hϱ : 0 < ϱ := Real.sqrt_pos.mpr hq_pos
  have hϱ_sq : ϱ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq_pos.le
  have hs_nn : 0 ≤ zMax R q := Real.sqrt_nonneg _
  calc
    (∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
        ENNReal.ofReal ‖(eucToDiskZ.symm (q, ζ) 2 - P 2) / ‖eucToDiskZ.symm (q, ζ) - P‖ ^ 3‖)
        = ∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
            ENNReal.ofReal (|ζ - P 2| / (Real.sqrt (ϱ ^ 2 + (ζ - P 2) ^ 2)) ^ 3) := by
          refine setLIntegral_congr_fun measurableSet_Icc (fun ζ _ => ?_)
          rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨_, _, h2⟩
          rw [norm_div, norm_pow, norm_norm, h2, Real.norm_eq_abs, dist_eucToDiskZ hP0 hP1 q ζ,
            hϱ_sq]
    _ ≤ ENNReal.ofReal (2 / ϱ) :=
          integral_abs_sub_inv_r_pow_three_half_le hϱ hs_nn (P 2)

/-! ### Step 2: `X = 0` and `Y = 0` by Odd Reflection Symmetry -/

private noncomputable def flipX : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (eucToDiskZ.trans (((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)).prodCongr
    (MeasurableEquiv.refl ℝ))).trans eucToDiskZ.symm

private noncomputable def flipY : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (eucToDiskZ.trans (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).prodCongr
    (MeasurableEquiv.refl ℝ))).trans eucToDiskZ.symm

private lemma mp_flipX : MeasurePreserving flipX volume volume :=
  mp_eucToDiskZ.symm.comp
    ((((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).prod
      (MeasurePreserving.id volume)).comp mp_eucToDiskZ)

private lemma mp_flipY : MeasurePreserving flipY volume volume :=
  mp_eucToDiskZ.symm.comp
    ((((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).prod
      (MeasurePreserving.id volume)).comp mp_eucToDiskZ)

private lemma flipX_coords (v : EuclideanSpace ℝ (Fin 3)) :
    flipX v 0 = -v 0 ∧ flipX v 1 = v 1 ∧ flipX v 2 = v 2 := by
  have h : flipX v = eucToDiskZ.symm ((-v 0, v 1), v 2) := by
    change eucToDiskZ.symm ((-(eucToDiskZ v).1.1, (eucToDiskZ v).1.2), (eucToDiskZ v).2) = _
    rw [eucToDiskZ_apply]
  rw [h]
  exact eucToDiskZ_symm_coords (-v 0) (v 1) (v 2)

private lemma flipY_coords (v : EuclideanSpace ℝ (Fin 3)) :
    flipY v 0 = v 0 ∧ flipY v 1 = -v 1 ∧ flipY v 2 = v 2 := by
  have h : flipY v = eucToDiskZ.symm ((v 0, -v 1), v 2) := by
    change eucToDiskZ.symm (((eucToDiskZ v).1.1, -(eucToDiskZ v).1.2), (eucToDiskZ v).2) = _
    rw [eucToDiskZ_apply]
  rw [h]
  exact eucToDiskZ_symm_coords (v 0) (-v 1) (v 2)

private lemma integral_X_eq_zero (R : ℝ) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 0 / ‖v - P‖ ^ 3 = 0 := by
  have hpre : flipX ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    ext v
    rcases flipX_coords v with ⟨h0, h1, h2⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖flipX v‖ = ‖v‖ := by
      rw [norm_euc, norm_euc, h0, h1, h2, neg_sq]
    rw [hnorm]
  have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3),
      flipX v 0 / ‖flipX v - P‖ ^ 3 = -(v 0 / ‖v - P‖ ^ 3) := by
    intro v
    rcases flipX_coords v with ⟨h0, h1, h2⟩
    have hdist : ‖flipX v - P‖ = ‖v - P‖ := by
      rw [norm_sub_euc, norm_sub_euc, h0, h1, h2, hP0, sub_zero, sub_zero, neg_sq]
    rw [h0, hdist, neg_div]
  have heq : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 0 / ‖v - P‖ ^ 3 =
      - ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 0 / ‖v - P‖ ^ 3 := by
    calc
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 0 / ‖v - P‖ ^ 3
          = ∫ v in flipX ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
              flipX v 0 / ‖flipX v - P‖ ^ 3 :=
            (mp_flipX.setIntegral_preimage_emb flipX.measurableEmbedding
              (fun v => v 0 / ‖v - P‖ ^ 3) (Metric.closedBall 0 R)).symm
      _ = ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, -(v 0 / ‖v - P‖ ^ 3) := by
            rw [hpre]
            simp_rw [hcongr]
      _ = - ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 0 / ‖v - P‖ ^ 3 :=
            integral_neg _
  linarith

private lemma integral_Y_eq_zero (R : ℝ) {P : EuclideanSpace ℝ (Fin 3)}
    (hP1 : P 1 = 0) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 1 / ‖v - P‖ ^ 3 = 0 := by
  have hpre : flipY ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    ext v
    rcases flipY_coords v with ⟨h0, h1, h2⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖flipY v‖ = ‖v‖ := by
      rw [norm_euc, norm_euc, h0, h1, h2, neg_sq]
    rw [hnorm]
  have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3),
      flipY v 1 / ‖flipY v - P‖ ^ 3 = -(v 1 / ‖v - P‖ ^ 3) := by
    intro v
    rcases flipY_coords v with ⟨h0, h1, h2⟩
    have hdist : ‖flipY v - P‖ = ‖v - P‖ := by
      rw [norm_sub_euc, norm_sub_euc, h0, h1, h2, hP1, sub_zero, sub_zero, neg_sq]
    rw [h1, hdist, neg_div]
  have heq : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 1 / ‖v - P‖ ^ 3 =
      - ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 1 / ‖v - P‖ ^ 3 := by
    calc
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 1 / ‖v - P‖ ^ 3
          = ∫ v in flipY ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
              flipY v 1 / ‖flipY v - P‖ ^ 3 :=
            (mp_flipY.setIntegral_preimage_emb flipY.measurableEmbedding
              (fun v => v 1 / ‖v - P‖ ^ 3) (Metric.closedBall 0 R)).symm
      _ = ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, -(v 1 / ‖v - P‖ ^ 3) := by
            rw [hpre]
            simp_rw [hcongr]
      _ = - ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 1 / ‖v - P‖ ^ 3 :=
            integral_neg _
  linarith

/-! ### Step 3: `Z`-Component via Cylindrical Coordinates and Integration by Parts -/

private noncomputable def innerZ (R a ϱ : ℝ) : ℝ :=
  1 / Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) -
    1 / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2))

private lemma integral_inner_zeta_eq {R : ℝ} {q : ℝ × ℝ} (hq : q ∈ disk R)
    (hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2) (a : ℝ) :
    ∫ ζ in Set.Icc (-zMax R q) (zMax R q),
        (ζ - a) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2)) ^ 3 =
      innerZ R a (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) := by
  let ϱ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hϱ : 0 < ϱ := Real.sqrt_pos.mpr hq_pos
  have hϱ_sq : ϱ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq_pos.le
  let s := zMax R q
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = R ^ 2 - (q.1 ^ 2 + q.2 ^ 2) := Real.sq_sqrt (sub_nonneg.mpr hq)
  let f : ℝ → ℝ := fun ζ => (ζ - a) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2)) ^ 3
  have hcont : Continuous f := by
    refine (continuous_id.sub continuous_const).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ =>
        Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv : ∀ ζ ∈ Set.uIcc (-s) s,
      HasDerivAt (fun t : ℝ => -(1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (t - a) ^ 2))) (f ζ) ζ := by
    intro ζ _
    simpa only [hϱ_sq] using hasDerivAt_inv_sqrt_quad ϱ a ζ hϱ
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-s) s)]
  have hsum_sq : q.1 ^ 2 + q.2 ^ 2 + s ^ 2 = R ^ 2 := by linarith [hs_sq]
  have h1 : q.1 ^ 2 + q.2 ^ 2 + (-s - a) ^ 2 = R ^ 2 + a ^ 2 + 2 * a * s := by
    calc
      q.1 ^ 2 + q.2 ^ 2 + (-s - a) ^ 2
          = (q.1 ^ 2 + q.2 ^ 2 + s ^ 2) + a ^ 2 + 2 * a * s := by ring
      _ = R ^ 2 + a ^ 2 + 2 * a * s := by rw [hsum_sq]
  have h2 : q.1 ^ 2 + q.2 ^ 2 + (s - a) ^ 2 = R ^ 2 + a ^ 2 - 2 * a * s := by
    calc
      q.1 ^ 2 + q.2 ^ 2 + (s - a) ^ 2
          = (q.1 ^ 2 + q.2 ^ 2 + s ^ 2) + a ^ 2 - 2 * a * s := by ring
      _ = R ^ 2 + a ^ 2 - 2 * a * s := by rw [hsum_sq]
  have hR_eq : R ^ 2 - ϱ ^ 2 = R ^ 2 - (q.1 ^ 2 + q.2 ^ 2) := by rw [hϱ_sq]
  dsimp only [innerZ]
  rw [show Real.sqrt (R ^ 2 - ϱ ^ 2) = s by dsimp only [s, zMax]; rw [hR_eq]]
  rw [h1, h2]
  ring

private lemma integral_ball_eq_disk_zeta {R : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      ∫ q in disk R,
        ∫ ζ in Set.Icc (-zMax R q) (zMax R q),
          (ζ - P 2) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - P 2) ^ 2)) ^ 3 := by
  have hz_int : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      (Metric.closedBall 0 R) := integrableOn_force_z_helper hR hP0 hP1
  let g : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => (p.2 - P 2) / (Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + (p.2 - P 2) ^ 2)) ^ 3
  have hg_on : IntegrableOn g (ballDiskZ R) := by
    have hcomp := (mp_eucToDiskZ.symm.integrableOn_comp_preimage
      eucToDiskZ.symm.measurableEmbedding
      (f := fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      (s := Metric.closedBall 0 R)).mpr hz_int
    rw [eucToDiskZ_symm_preimage_ball hR] at hcomp
    refine hcomp.congr_fun ?_ (measurableSet_ballDiskZ R)
    rintro ⟨q, ζ⟩ _
    rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨_, _, h2⟩
    simp only [Function.comp_apply, g, h2, dist_eucToDiskZ hP0 hP1 q ζ]
  have hg_ind : Integrable ((ballDiskZ R).indicator g) :=
    (integrable_indicator_iff (measurableSet_ballDiskZ R)).mpr hg_on
  have hcongr_ball : ∀ p : (ℝ × ℝ) × ℝ,
      (eucToDiskZ.symm p 2 - P 2) / ‖eucToDiskZ.symm p - P‖ ^ 3 = g p := by
    rintro ⟨q, ζ⟩
    rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨_, _, h2⟩
    dsimp only [g]
    rw [h2, dist_eucToDiskZ hP0 hP1 q ζ]
  calc
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (v 2 - P 2) / ‖v - P‖ ^ 3
        = ∫ p in ballDiskZ R, g p := by
          rw [← eucToDiskZ_symm_preimage_ball hR]
          simp_rw [← hcongr_ball]
          exact mp_eucToDiskZ.symm.setIntegral_preimage_emb eucToDiskZ.symm.measurableEmbedding
            (fun v => (v 2 - P 2) / ‖v - P‖ ^ 3) (Metric.closedBall 0 R) |>.symm
    _ = ∫ p, (ballDiskZ R).indicator g p :=
          (integral_indicator (measurableSet_ballDiskZ R)).symm
    _ = ∫ q : ℝ × ℝ, ∫ ζ : ℝ, (ballDiskZ R).indicator g (q, ζ) :=
          integral_prod ((ballDiskZ R).indicator g) hg_ind
    _ = ∫ q : ℝ × ℝ, (disk R).indicator (fun q =>
          ∫ ζ in Set.Icc (-zMax R q) (zMax R q), g (q, ζ)) q := by
          refine integral_congr_ae (ae_of_all _ (fun q => ?_))
          by_cases hq : q ∈ disk R
          · rw [Set.indicator_of_mem hq, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (ae_of_all _ (fun ζ => ?_))
            dsimp only
            by_cases hζ : ζ ∈ Set.Icc (-zMax R q) (zMax R q)
            · rw [Set.indicator_of_mem (show (q, ζ) ∈ ballDiskZ R from ⟨hq, hζ⟩),
                Set.indicator_of_mem hζ]
            · rw [Set.indicator_of_notMem (fun h : (q, ζ) ∈ ballDiskZ R => hζ h.2),
                Set.indicator_of_notMem hζ]
          · rw [Set.indicator_of_notMem hq]
            have hzero : (fun ζ : ℝ => (ballDiskZ R).indicator g (q, ζ)) = fun _ => 0 := by
              ext ζ
              exact Set.indicator_of_notMem (fun h : (q, ζ) ∈ ballDiskZ R => hq h.1) _
            dsimp only
            rw [hzero, integral_zero]
    _ = ∫ q in disk R, ∫ ζ in Set.Icc (-zMax R q) (zMax R q), g (q, ζ) :=
          integral_indicator (measurableSet_disk R)

private lemma rho_div_quad_bound {R a ϱ : ℝ} (hϱ : 0 < ϱ) (hϱR : ϱ ≤ R) :
    0 ≤ ϱ / Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) ∧
      ϱ / Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) ≤ 1 ∧
      0 ≤ ϱ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) ∧
      ϱ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) ≤ 1 := by
  have hs2 : Real.sqrt (R ^ 2 - ϱ ^ 2) ^ 2 = R ^ 2 - ϱ ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have h1 : ϱ ^ 2 ≤ R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2) := by
    have hsq : 0 ≤ (Real.sqrt (R ^ 2 - ϱ ^ 2) + a) ^ 2 := sq_nonneg _
    nlinarith [hs2]
  have h2 : ϱ ^ 2 ≤ R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2) := by
    have hsq : 0 ≤ (Real.sqrt (R ^ 2 - ϱ ^ 2) - a) ^ 2 := sq_nonneg _
    nlinarith [hs2]
  have hrt1 : ϱ ≤ Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) := by
    conv_lhs => rw [← Real.sqrt_sq hϱ.le]
    exact Real.sqrt_le_sqrt h1
  have hrt2 : ϱ ≤ Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) := by
    conv_lhs => rw [← Real.sqrt_sq hϱ.le]
    exact Real.sqrt_le_sqrt h2
  refine ⟨by positivity, (div_le_one (hϱ.trans_le hrt1)).mpr hrt1,
    by positivity, (div_le_one (hϱ.trans_le hrt2)).mpr hrt2⟩

private lemma integral_disk_eq_rho_interval {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ q in disk R,
        ∫ ζ in Set.Icc (-zMax R q) (zMax R q),
          (ζ - a) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2)) ^ 3) =
      (2 * Real.pi) * ∫ ϱ in (0 : ℝ)..R, ϱ * innerZ R a ϱ := by
  let Fq : ℝ × ℝ → ℝ := fun q =>
    ∫ ζ in Set.Icc (-zMax R q) (zMax R q),
      (ζ - a) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2)) ^ 3
  let B_pol : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
  let H_pol : ℝ × ℝ → ℝ := fun p => p.1 * innerZ R a p.1
  have hB_meas : MeasurableSet B_pol := measurableSet_Ioc.prod measurableSet_Ioo
  have hB_sub : B_pol ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
  have hH_meas : Measurable H_pol := by
    have hs : Measurable fun p : ℝ × ℝ => Real.sqrt (R ^ 2 - p.1 ^ 2) := by fun_prop
    have hr1 : Measurable fun p : ℝ × ℝ =>
        Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - p.1 ^ 2)) := by fun_prop
    have hr2 : Measurable fun p : ℝ × ℝ =>
        Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - p.1 ^ 2)) := by fun_prop
    exact measurable_fst.mul ((measurable_const.div hr1).sub (measurable_const.div hr2))
  have hH_int : IntegrableOn H_pol B_pol := by
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => (2 : ℝ)) B_pol := by
      refine integrableOn_const ?_
      dsimp only [B_pol]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    refine hconst.mono' hH_meas.aestronglyMeasurable ?_
    refine (ae_restrict_mem hB_meas).mono (fun ⟨ϱ, φ⟩ hp => ?_)
    have hb := rho_div_quad_bound (a := a) hp.1.1 hp.1.2
    dsimp only [H_pol, innerZ]
    rw [mul_sub, mul_one_div, mul_one_div, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  have hcongr_pol : ∀ p ∈ polarCoord.target,
      p.1 • ((disk R).indicator Fq) (polarCoord.symm p) = B_pol.indicator H_pol p := by
    rintro ⟨ϱ, φ⟩ hp
    rw [polarCoord_target, Set.mem_prod] at hp
    have hϱ_pos : 0 < ϱ := hp.1
    have hsq : (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 = ϱ ^ 2 := by
      calc
        (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 =
            ϱ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = ϱ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem_iff : polarCoord.symm (ϱ, φ) ∈ disk R ↔ (ϱ, φ) ∈ B_pol := by
      simp only [disk, B_pol, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod,
        Set.mem_Ioc, hϱ_pos, true_and, hp.2, and_true, hsq]
      rw [sq_le_sq₀ hϱ_pos.le hR.le]
    by_cases hmem : (ϱ, φ) ∈ B_pol
    · have hmemD : polarCoord.symm (ϱ, φ) ∈ disk R := hmem_iff.mpr hmem
      have hq_pos : 0 < (polarCoord.symm (ϱ, φ)).1 ^ 2 +
          (polarCoord.symm (ϱ, φ)).2 ^ 2 := by
        rw [polarCoord_symm_apply]
        dsimp only
        rw [hsq]
        exact sq_pos_of_pos hϱ_pos
      have hrt : Real.sqrt ((polarCoord.symm (ϱ, φ)).1 ^ 2 +
          (polarCoord.symm (ϱ, φ)).2 ^ 2) = ϱ := by
        rw [polarCoord_symm_apply]
        dsimp only
        rw [hsq, Real.sqrt_sq hϱ_pos.le]
      rw [Set.indicator_of_mem hmemD, Set.indicator_of_mem hmem, smul_eq_mul]
      dsimp only [Fq, H_pol]
      rw [integral_inner_zeta_eq hmemD hq_pos a, hrt]
    · have hnotD : polarCoord.symm (ϱ, φ) ∉ disk R := fun h => hmem (hmem_iff.mp h)
      rw [Set.indicator_of_notMem hnotD, Set.indicator_of_notMem hmem, smul_zero]
  calc
    (∫ q in disk R, Fq q)
        = ∫ q, (disk R).indicator Fq q := (integral_indicator (measurableSet_disk R)).symm
    _ = ∫ p in polarCoord.target, p.1 • ((disk R).indicator Fq) (polarCoord.symm p) :=
          (integral_comp_polarCoord_symm ((disk R).indicator Fq)).symm
    _ = ∫ p in polarCoord.target, B_pol.indicator H_pol p :=
          setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr_pol
    _ = ∫ p in polarCoord.target ∩ B_pol, H_pol p := setIntegral_indicator hB_meas
    _ = ∫ p in B_pol, H_pol p := by rw [Set.inter_eq_right.mpr hB_sub]
    _ = ∫ ϱ in Set.Ioc (0 : ℝ) R, ∫ _φ in Set.Ioo (-Real.pi) Real.pi, ϱ * innerZ R a ϱ :=
          setIntegral_prod H_pol hH_int
    _ = ∫ ϱ in Set.Ioc (0 : ℝ) R, (2 * Real.pi) * (ϱ * innerZ R a ϱ) := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun ϱ _ => ?_)
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
            sub_neg_eq_add, ← two_mul, smul_eq_mul]
    _ = (2 * Real.pi) * ∫ ϱ in (0 : ℝ)..R, ϱ * innerZ R a ϱ := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hR.le]

private noncomputable def gMinus (R a t : ℝ) : ℝ :=
  t / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * t)

private noncomputable def gPlus (R a t : ℝ) : ℝ :=
  t / Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * t)

private lemma hasDerivAt_zMax_rho {R ϱ : ℝ} (hϱ : 0 < ϱ) (hϱR : ϱ < R) :
    HasDerivAt (fun r : ℝ => Real.sqrt (R ^ 2 - r ^ 2))
      (-ϱ / Real.sqrt (R ^ 2 - ϱ ^ 2)) ϱ := by
  have hw : 0 < R ^ 2 - ϱ ^ 2 := by nlinarith
  have hsub : HasDerivAt (fun r : ℝ => R ^ 2 - r ^ 2) (-2 * ϱ) ϱ := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ϱ) ϱ := by
      simpa using hasDerivAt_pow 2 ϱ
    exact ((hasDerivAt_const ϱ (R ^ 2)).fun_sub hsq).congr_deriv (by ring)
  refine (hsub.sqrt hw.ne').congr_deriv ?_
  ring

private lemma intervalIntegrable_rho_terms {R : ℝ} (hR : 0 < R) (a : ℝ) :
    IntervalIntegrable (fun ϱ => ϱ / Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)))
        volume 0 R ∧
      IntervalIntegrable
        (fun ϱ => ϱ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)))
        volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 R) := integrableOn_const (by simp)
  have hm1 : Measurable fun ϱ : ℝ =>
      ϱ / Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) := by
    exact measurable_id.div (by fun_prop : Continuous fun ϱ : ℝ =>
      Real.sqrt (R ^ 2 + a ^ 2 + 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2))).measurable
  have hm2 : Measurable fun ϱ : ℝ =>
      ϱ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2)) := by
    exact measurable_id.div (by fun_prop : Continuous fun ϱ : ℝ =>
      Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * Real.sqrt (R ^ 2 - ϱ ^ 2))).measurable
  constructor
  · refine hconst.mono' hm1.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono (fun ϱ hϱ => ?_)
    have hb := rho_div_quad_bound (a := a) hϱ.1 hϱ.2
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2.1
  · refine hconst.mono' hm2.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono (fun ϱ hϱ => ?_)
    have hb := rho_div_quad_bound (a := a) hϱ.1 hϱ.2
    rw [Real.norm_of_nonneg hb.2.2.1]
    exact hb.2.2.2

private lemma intervalIntegrable_gMinus_0_R {R : ℝ} (hR : 0 < R) (a : ℝ) :
    IntervalIntegrable (gMinus R a) volume 0 R ∧ IntervalIntegrable (gPlus R a) volume 0 R := by
  let f : ℝ → ℝ := fun ϱ => Real.sqrt (R ^ 2 - ϱ ^ 2)
  let f' : ℝ → ℝ := fun ϱ => -ϱ / Real.sqrt (R ^ 2 - ϱ ^ 2)
  have hf_cont : ContinuousOn f (Set.uIcc 0 R) := by fun_prop
  have hderiv : ∀ ϱ ∈ Set.Ioo (min 0 R) (max 0 R), HasDerivAt f (f' ϱ) ϱ := by
    intro ϱ hϱ
    rw [min_eq_left hR.le, max_eq_right hR.le] at hϱ
    exact hasDerivAt_zMax_rho hϱ.1 hϱ.2
  have hf'_nonpos : ∀ ϱ ∈ Set.Ioo (min 0 R) (max 0 R), f' ϱ ≤ 0 := by
    intro ϱ hϱ
    rw [min_eq_left hR.le, max_eq_right hR.le] at hϱ
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hϱ.1]) (Real.sqrt_nonneg _)
  have hf0 : f 0 = R := by dsimp only [f]; simp [Real.sqrt_sq hR.le]
  have hfR : f R = 0 := by dsimp only [f]; simp
  have hterms := intervalIntegrable_rho_terms hR a
  have hcongr_minus : IntervalIntegrable (fun ϱ => f' ϱ • (gMinus R a ∘ f) ϱ) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
    have ht := (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hterms.2.neg
    refine ht.congr_fun (fun ϱ hϱ => ?_) measurableSet_Ioo
    have hs_pos : 0 < Real.sqrt (R ^ 2 - ϱ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hϱ.1, hϱ.2])
    dsimp only [Function.comp_apply, f', f, gMinus, smul_eq_mul, Pi.neg_apply]
    field_simp [hs_pos.ne']
  have hcongr_plus : IntervalIntegrable (fun ϱ => f' ϱ • (gPlus R a ∘ f) ϱ) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
    have ht := (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hterms.1.neg
    refine ht.congr_fun (fun ϱ hϱ => ?_) measurableSet_Ioo
    have hs_pos : 0 < Real.sqrt (R ^ 2 - ϱ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hϱ.1, hϱ.2])
    dsimp only [Function.comp_apply, f', f, gPlus, smul_eq_mul, Pi.neg_apply]
    field_simp [hs_pos.ne']
  have hg_minus : IntervalIntegrable (gMinus R a) volume 0 R := by
    have hres := (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
      hf_cont hderiv hf'_nonpos).mp hcongr_minus
    rw [hf0, hfR] at hres
    exact hres.symm
  have hg_plus : IntervalIntegrable (gPlus R a) volume 0 R := by
    have hres := (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
      hf_cont hderiv hf'_nonpos).mp hcongr_plus
    rw [hf0, hfR] at hres
    exact hres.symm
  exact ⟨hg_minus, hg_plus⟩

private lemma integral_rho_eq_neg_integral_gMinus {R : ℝ} (hR : 0 < R) (a : ℝ) :
    ∫ ϱ in (0 : ℝ)..R, ϱ * innerZ R a ϱ = - ∫ t in (-R)..R, gMinus R a t := by
  let f : ℝ → ℝ := fun ϱ => Real.sqrt (R ^ 2 - ϱ ^ 2)
  let f' : ℝ → ℝ := fun ϱ => -ϱ / Real.sqrt (R ^ 2 - ϱ ^ 2)
  have hf_cont : ContinuousOn f (Set.uIcc 0 R) := by fun_prop
  have hderiv : ∀ ϱ ∈ Set.Ioo (min 0 R) (max 0 R), HasDerivAt f (f' ϱ) ϱ := by
    intro ϱ hϱ
    rw [min_eq_left hR.le, max_eq_right hR.le] at hϱ
    exact hasDerivAt_zMax_rho hϱ.1 hϱ.2
  have hf'_nonpos : ∀ ϱ ∈ Set.Ioo (min 0 R) (max 0 R), f' ϱ ≤ 0 := by
    intro ϱ hϱ
    rw [min_eq_left hR.le, max_eq_right hR.le] at hϱ
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hϱ.1]) (Real.sqrt_nonneg _)
  have hf0 : f 0 = R := by dsimp only [f]; simp [Real.sqrt_sq hR.le]
  have hfR : f R = 0 := by dsimp only [f]; simp
  have hcongr_uIcc : Set.EqOn (fun ϱ => ϱ * innerZ R a ϱ)
      (fun ϱ => f' ϱ • ((fun t => gMinus R a t - gPlus R a t) ∘ f) ϱ) (Set.uIcc 0 R) := by
    intro ϱ hϱ
    rw [Set.uIcc_of_le hR.le] at hϱ
    dsimp only [Function.comp_apply, f', f, innerZ, gMinus, gPlus, smul_eq_mul]
    rcases eq_or_lt_of_le hϱ.1 with rfl | hϱ_pos
    · simp
    · rcases eq_or_lt_of_le hϱ.2 with rfl | hϱ_lt
      · simp
      · have hs_pos : 0 < Real.sqrt (R ^ 2 - ϱ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
        field_simp [hs_pos.ne']
        ring
  have hint := intervalIntegrable_gMinus_0_R hR a
  have hleft_neg : ∫ t in (0 : ℝ)..R, gPlus R a t = - ∫ t in (-R)..0, gMinus R a t := by
    have hgp : ∀ t : ℝ, gPlus R a t = -(gMinus R a (-t)) := by
      intro t
      dsimp only [gPlus, gMinus]
      rw [mul_neg, sub_neg_eq_add, neg_div, neg_neg]
    simp_rw [hgp, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero]
  have hint_neg : IntervalIntegrable (gMinus R a) volume (-R) 0 := by
    have hcomp : IntervalIntegrable (fun t => gMinus R a (-t)) volume 0 R := by
      refine hint.2.neg.congr_ae (ae_of_all _ (fun t => ?_))
      dsimp only [Pi.neg_apply, gPlus, gMinus]
      rw [mul_neg, sub_neg_eq_add, neg_div]
    exact (IntervalIntegrable.iff_comp_neg).mpr (by simpa only [neg_neg, neg_zero] using hcomp.symm)
  calc
    ∫ ϱ in (0 : ℝ)..R, ϱ * innerZ R a ϱ
        = ∫ ϱ in (0 : ℝ)..R, f' ϱ • ((fun t => gMinus R a t - gPlus R a t) ∘ f) ϱ :=
          intervalIntegral.integral_congr hcongr_uIcc
    _ = ∫ t in R..(0 : ℝ), (gMinus R a t - gPlus R a t) := by
          have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
            (g := fun t => gMinus R a t - gPlus R a t) hf_cont hderiv hf'_nonpos
          rw [hf0, hfR] at hsub
          exact hsub
    _ = - ∫ t in (0 : ℝ)..R, (gMinus R a t - gPlus R a t) :=
          intervalIntegral.integral_symm 0 R
    _ = (∫ t in (0 : ℝ)..R, gPlus R a t) - (∫ t in (0 : ℝ)..R, gMinus R a t) := by
          rw [intervalIntegral.integral_sub hint.1 hint.2]
          ring
    _ = -((∫ t in (-R)..0, gMinus R a t) + (∫ t in (0 : ℝ)..R, gMinus R a t)) := by
          rw [hleft_neg]
          ring
    _ = - ∫ t in (-R)..R, gMinus R a t := by
          rw [intervalIntegral.integral_add_adjacent_intervals hint_neg hint.1]

private lemma quad_pos_on_Ioo {R : ℝ} (a : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-R) R) :
    0 < R ^ 2 + a ^ 2 - 2 * a * t := by
  have ht2 : t ^ 2 < R ^ 2 := by nlinarith [ht.1, ht.2]
  nlinarith [sq_nonneg (t - a)]

private lemma integral_sqrt_quad_eq {R a : ℝ} (hR : 0 < R) (ha : a ≠ 0) :
    ∫ s in (-R)..R, Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * s) =
      (|R + a| ^ 3 - |R - a| ^ 3) / (3 * a) := by
  let w : ℝ → ℝ := fun s => R ^ 2 + a ^ 2 - 2 * a * s
  let F : ℝ → ℝ := fun s => -(1 / (3 * a)) * (w s * Real.sqrt (w s))
  have hcont : ContinuousOn (fun s => Real.sqrt (w s)) (Set.Icc (-R) R) := by fun_prop
  have hderiv : ∀ s ∈ Set.Ioo (-R) R, HasDerivAt F (Real.sqrt (w s)) s := by
    intro s hs
    have hw_pos : 0 < w s := quad_pos_on_Ioo a hs
    have hsqrt_pos : 0 < Real.sqrt (w s) := Real.sqrt_pos.mpr hw_pos
    have hsqrt_sq : Real.sqrt (w s) * Real.sqrt (w s) = w s := Real.mul_self_sqrt hw_pos.le
    have hw_deriv : HasDerivAt w (-2 * a) s := by
      have h1 := (hasDerivAt_const s (R ^ 2 + a ^ 2)).fun_sub
        ((hasDerivAt_id s).const_mul (2 * a))
      exact h1.congr_deriv (by ring)
    have hmul_deriv : HasDerivAt (fun t : ℝ => t * Real.sqrt t)
        (1 * Real.sqrt (w s) + w s * (1 / (2 * Real.sqrt (w s)))) (w s) :=
      (hasDerivAt_id (w s)).mul ((hasDerivAt_id (w s)).sqrt hw_pos.ne')
    have hcomp := (hmul_deriv.comp s hw_deriv).const_mul (-(1 / (3 * a)))
    refine hcomp.congr_deriv ?_
    field_simp [hsqrt_pos.ne', ha]
    linarith [hsqrt_sq]
  have hF_cont : Continuous F := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith) hderiv
    (hcont.intervalIntegrable_of_Icc (by linarith))
    hF_cont.continuousAt.continuousWithinAt hF_cont.continuousAt.continuousWithinAt]
  have hw_negR : w (-R) = (R + a) ^ 2 := by dsimp only [w]; ring
  have hw_posR : w R = (R - a) ^ 2 := by dsimp only [w]; ring
  have h1 : Real.sqrt (w (-R)) = |R + a| := by rw [hw_negR, Real.sqrt_sq_eq_abs]
  have h2 : Real.sqrt (w R) = |R - a| := by rw [hw_posR, Real.sqrt_sq_eq_abs]
  have ha1 : (R + a) ^ 2 = |R + a| ^ 2 := (sq_abs (R + a)).symm
  have ha2 : (R - a) ^ 2 = |R - a| ^ 2 := (sq_abs (R - a)).symm
  dsimp only [F]
  rw [h1, h2, hw_negR, hw_posR, ha1, ha2]
  field_simp [ha]
  ring

private lemma integral_gMinus_eq {R : ℝ} (hR : 0 < R) (a : ℝ) :
    ∫ s in (-R)..R, gMinus R a s =
      if a = 0 then 0
      else -(R / a) * (|R - a| + |R + a|) + (|R + a| ^ 3 - |R - a| ^ 3) / (3 * a ^ 2) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [ite_true]
    have hcongr : Set.EqOn (gMinus R 0) (fun s => s / R) (Set.uIcc (-R) R) := by
      intro s _
      dsimp only [gMinus]
      simp [Real.sqrt_sq hR.le]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ s ∈ Set.uIcc (-R) R, HasDerivAt (fun t : ℝ => t ^ 2 / (2 * R)) (s / R) s := by
      intro s _
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      refine (hsq.div_const (2 * R)).congr_deriv ?_
      field_simp [hR.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => t / R).intervalIntegrable (-R) R)]
    ring
  · rw [ite_eq_right ha]
    let w : ℝ → ℝ := fun s => R ^ 2 + a ^ 2 - 2 * a * s
    let v : ℝ → ℝ := fun s => -(1 / a) * Real.sqrt (w s)
    let v' : ℝ → ℝ := fun s => 1 / Real.sqrt (w s)
    have hv_cont : ContinuousOn v (Set.uIcc (-R) R) := by fun_prop
    have hv_deriv : ∀ s ∈ Set.Ioo (min (-R) R) (max (-R) R), HasDerivAt v (v' s) s := by
      intro s hs
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
      have hw_pos : 0 < w s := quad_pos_on_Ioo a hs
      have hsqrt_pos : 0 < Real.sqrt (w s) := Real.sqrt_pos.mpr hw_pos
      have hw_deriv : HasDerivAt w (-2 * a) s := by
        have h1 := (hasDerivAt_const s (R ^ 2 + a ^ 2)).fun_sub
          ((hasDerivAt_id s).const_mul (2 * a))
        exact h1.congr_deriv (by ring)
      have hv_d := (hw_deriv.sqrt hw_pos.ne').const_mul (-(1 / a))
      refine hv_d.congr_deriv ?_
      dsimp only [v']
      field_simp [ha, hsqrt_pos.ne']
    have hv'_int : IntervalIntegrable v' volume (-R) R :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg hv_cont hv_deriv
        (fun s _ => by dsimp only [v']; positivity)
    have hu_cont : ContinuousOn (fun s : ℝ => s) (Set.uIcc (-R) R) := continuous_id.continuousOn
    have hu_deriv : ∀ s ∈ Set.Ioo (min (-R) R) (max (-R) R), HasDerivAt (fun t : ℝ => t) 1 s :=
      fun s _ => hasDerivAt_id s
    have hu'_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-R) R :=
      intervalIntegrable_const
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hmul_eq : ∀ s : ℝ, gMinus R a s = s * v' s := fun s => by
      dsimp only [gMinus, v', w]
      ring
    simp_rw [hmul_eq]
    rw [hibp]
    have hw_negR : w (-R) = (R + a) ^ 2 := by dsimp only [w]; ring
    have hw_posR : w R = (R - a) ^ 2 := by dsimp only [w]; ring
    have h1 : Real.sqrt (w (-R)) = |R + a| := by rw [hw_negR, Real.sqrt_sq_eq_abs]
    have h2 : Real.sqrt (w R) = |R - a| := by rw [hw_posR, Real.sqrt_sq_eq_abs]
    have hv_int_eq : ∫ s in (-R)..R, 1 * v s =
        -(1 / a) * ∫ s in (-R)..R, Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * s) := by
      have hv_simp : ∀ s : ℝ, 1 * v s = -(1 / a) * Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * s) :=
        fun s => by dsimp only [v, w]; ring
      simp_rw [hv_simp, intervalIntegral.integral_const_mul]
    rw [hv_int_eq, integral_sqrt_quad_eq hR ha]
    dsimp only [v]
    rw [h1, h2]
    field_simp [ha]
    ring

private lemma gMinus_val_inside {R a : ℝ} (hR : 0 < R) (ha : |a| ≤ R) :
    ∫ s in (-R)..R, gMinus R a s = 2 * a / 3 := by
  rw [integral_gMinus_eq hR a]
  rcases eq_or_ne a 0 with rfl | ha_ne
  · simp
  · rw [ite_eq_right ha_ne]
    have hle := abs_le.mp ha
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    field_simp [ha_ne]
    ring

private lemma gMinus_val_above {R a : ℝ} (hR : 0 < R) (ha : R < a) :
    ∫ s in (-R)..R, gMinus R a s = 2 * R ^ 3 / (3 * a ^ 2) := by
  have ha_pos : 0 < a := hR.trans ha
  rw [integral_gMinus_eq hR a, ite_eq_right ha_pos.ne']
  have habs1 : |R - a| = a - R := by rw [abs_of_neg (by linarith)]; ring
  have habs2 : |R + a| = R + a := abs_of_nonneg (by linarith)
  rw [habs1, habs2]
  field_simp [ha_pos.ne']
  ring

private lemma gMinus_val_below {R a : ℝ} (hR : 0 < R) (ha : a < -R) :
    ∫ s in (-R)..R, gMinus R a s = -(2 * R ^ 3 / (3 * a ^ 2)) := by
  have ha_neg : a < 0 := by linarith
  rw [integral_gMinus_eq hR a, ite_eq_right ha_neg.ne]
  have habs1 : |R - a| = R - a := abs_of_nonneg (by linarith)
  have habs2 : |R + a| = -(R + a) := abs_of_nonpos (by linarith)
  rw [habs1, habs2]
  field_simp [ha_neg.ne]
  ring

private lemma gMinus_val_outside {R a : ℝ} (hR : 0 < R) (ha : R < |a|) :
    ∫ s in (-R)..R, gMinus R a s = 2 * R ^ 3 * a / (3 * |a| ^ 3) := by
  rcases lt_or_gt_of_ne (abs_pos.mp (hR.trans ha) : a ≠ 0) with ha_neg | ha_pos
  · have hlt : a < -R := by rw [abs_of_neg ha_neg] at ha; linarith
    rw [gMinus_val_below hR hlt, abs_of_neg ha_neg]
    field_simp [ha_neg.ne]
  · have hgt : R < a := by rwa [abs_of_pos ha_pos] at ha
    rw [gMinus_val_above hR hgt, abs_of_pos ha_pos]
    field_simp [ha_pos.ne']

private lemma integral_Z_eq_neg_two_pi_gMinus {R : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      -(2 * Real.pi) * ∫ s in (-R)..R, gMinus R (P 2) s := by
  rw [integral_ball_eq_disk_zeta hR hP0 hP1, integral_disk_eq_rho_interval hR (P 2),
    integral_rho_eq_neg_integral_gMinus hR (P 2)]
  ring

end Problem4158

/-! ### Public Theorems (Euclidean Space Form) -/

/-- Integrability of the `X`-component gravitational kernel `v 0 / ‖v - P‖ ^ 3` on
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R` for any `R > 0` and axial point `P`
(`P 0 = 0`, `P 1 = 0`), including `|P 2| ≤ R`. -/
public theorem integrableOn_gravitationalForceX_euclidean
    {R : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 0 / ‖v - P‖ ^ 3)
      (Metric.closedBall 0 R) :=
  Problem4158.integrableOn_force_xy_helper hR hP0 hP1 0

/-- Integrability of the `Y`-component gravitational kernel `v 1 / ‖v - P‖ ^ 3` on
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R` for any `R > 0` and axial point `P`
(`P 0 = 0`, `P 1 = 0`), including `|P 2| ≤ R`. -/
public theorem integrableOn_gravitationalForceY_euclidean
    {R : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 1 / ‖v - P‖ ^ 3)
      (Metric.closedBall 0 R) :=
  Problem4158.integrableOn_force_xy_helper hR hP0 hP1 1

/-- Integrability of the `Z`-component gravitational kernel `(v 2 - P 2) / ‖v - P‖ ^ 3` on
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R` for any `R > 0` and axial point `P`
(`P 0 = 0`, `P 1 = 0`), including `|P 2| ≤ R`. -/
public theorem integrableOn_gravitationalForceZ_euclidean
    {R : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      (Metric.closedBall 0 R) :=
  Problem4158.integrableOn_force_z_helper hR hP0 hP1

/-- Demidovich Problem 4158 (`X`-component, Euclidean form):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∫ v in Metric.closedBall 0 R, v 0 / ‖v - P‖ ^ 3 = 0`. -/
public theorem gravitationalForceX_euclidean
    {R : ℝ} (hR : 0 < R) (G m M : ℝ) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 0 / ‖v - P‖ ^ 3 = 0 := by
  have _ := hR
  have _ := hP1
  rw [Problem4158.integral_X_eq_zero R hP0, mul_zero]

/-- Demidovich Problem 4158 (`Y`-component, Euclidean form):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∫ v in Metric.closedBall 0 R, v 1 / ‖v - P‖ ^ 3 = 0`. -/
public theorem gravitationalForceY_euclidean
    {R : ℝ} (hR : 0 < R) (G m M : ℝ) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 1 / ‖v - P‖ ^ 3 = 0 := by
  have _ := hR
  have _ := hP0
  rw [Problem4158.integral_Y_eq_zero R hP1, mul_zero]

/-- Demidovich Problem 4158 (`Z`-component, Euclidean form, inside `|P 2| ≤ R`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∫ v in Metric.closedBall 0 R, (v 2 - P 2) / ‖v - P‖ ^ 3 =`
`-(G * m * M * P 2 / R ^ 3)`. -/
public theorem gravitationalForceZ_inside_euclidean
    {R G m M : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (ha : |P 2| ≤ R) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      -(G * m * M * P 2 / R ^ 3) := by
  rw [Problem4158.integral_Z_eq_neg_two_pi_gMinus hR hP0 hP1,
    Problem4158.gMinus_val_inside hR ha]
  field_simp [hR.ne', Real.pi_ne_zero]
  ring

/-- Demidovich Problem 4158 (`Z`-component, Euclidean form, outside `R < |P 2|`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∫ v in Metric.closedBall 0 R, (v 2 - P 2) / ‖v - P‖ ^ 3 =`
`-(G * m * M * P 2 / |P 2| ^ 3)`. -/
public theorem gravitationalForceZ_outside_euclidean
    {R G m M : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (ha : R < |P 2|) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      -(G * m * M * P 2 / |P 2| ^ 3) := by
  have ha0 : P 2 ≠ 0 := abs_pos.mp (hR.trans ha)
  rw [Problem4158.integral_Z_eq_neg_two_pi_gMinus hR hP0 hP1,
    Problem4158.gMinus_val_outside hR ha]
  field_simp [hR.ne', Real.pi_ne_zero, ha0]
  ring

/-- Demidovich Problem 4158 (`Z`-component, Euclidean form, above `R < P 2`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∫ v in Metric.closedBall 0 R, (v 2 - P 2) / ‖v - P‖ ^ 3 =`
`-(G * m * M / P 2 ^ 2)`. -/
public theorem gravitationalForceZ_above_euclidean
    {R G m M : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (ha : R < P 2) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      -(G * m * M / P 2 ^ 2) := by
  have ha_pos : 0 < P 2 := hR.trans ha
  rw [gravitationalForceZ_outside_euclidean hR hP0 hP1 (by rwa [abs_of_pos ha_pos]),
    abs_of_pos ha_pos]
  field_simp [ha_pos.ne']

/-- Demidovich Problem 4158 (`Z`-component, Euclidean form, below `P 2 < -R`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∫ v in Metric.closedBall 0 R, (v 2 - P 2) / ‖v - P‖ ^ 3 =`
`G * m * M / P 2 ^ 2`. -/
public theorem gravitationalForceZ_below_euclidean
    {R G m M : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (ha : P 2 < -R) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      G * m * M / P 2 ^ 2 := by
  have ha_neg : P 2 < 0 := by linarith
  have ha_abs : R < |P 2| := by rw [abs_of_neg ha_neg]; linarith
  rw [gravitationalForceZ_outside_euclidean hR hP0 hP1 ha_abs, abs_of_neg ha_neg]
  field_simp [ha_neg.ne]

/-! ### Cartesian `ℝ × ℝ × ℝ` Form -/

namespace Problem4158

private lemma cart_preimage_ball {R : ℝ} (hR : 0 < R) :
    cartToEuc ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R =
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} := by
  ext ⟨ξ, η, ζ⟩
  rcases cartToEuc_coords ξ η ζ with ⟨h0, h1, h2⟩
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  rw [← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sq_euc, h0, h1, h2]

private lemma cart_dist_axial (a : ℝ) (p : ℝ × ℝ × ℝ) :
    ‖cartToEuc p - cartToEuc (0, 0, a)‖ =
      Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2) := by
  rcases cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, hp1, hp2⟩
  rcases cartToEuc_coords 0 0 a with ⟨ha0, ha1, ha2⟩
  rw [norm_sub_euc, hp0, hp1, hp2, ha0, ha1, ha2, sub_zero, sub_zero]

private lemma cart_integrableOn_component {R : ℝ} (hR : 0 < R)
    (fe : EuclideanSpace ℝ (Fin 3) → ℝ)
    (heuc : IntegrableOn fe (Metric.closedBall 0 R))
    (fc : ℝ × ℝ × ℝ → ℝ) (hcongr : ∀ p : ℝ × ℝ × ℝ, fe (cartToEuc p) = fc p) :
    IntegrableOn fc {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} := by
  have hcomp := (mp_cartToEuc.integrableOn_comp_preimage cartToEuc.measurableEmbedding
    (f := fe) (s := Metric.closedBall 0 R)).mpr heuc
  rw [cart_preimage_ball hR] at hcomp
  refine hcomp.congr_fun (fun p _ => hcongr p) ?_
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

private lemma cart_integral_bridge {R : ℝ} (hR : 0 < R)
    (fe : EuclideanSpace ℝ (Fin 3) → ℝ) (fc : ℝ × ℝ × ℝ → ℝ)
    (hcongr : ∀ p : ℝ × ℝ × ℝ, fe (cartToEuc p) = fc p) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2}, fc p) =
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, fe v := by
  rw [← cart_preimage_ball hR]
  simp_rw [← hcongr]
  exact mp_cartToEuc.setIntegral_preimage_emb cartToEuc.measurableEmbedding
    fe (Metric.closedBall 0 R)

end Problem4158

/-- Integrability of the Cartesian `X`-component kernel
`p.1 / (√(p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3` on `{ξ² + η² + ζ² ≤ R²}`. -/
public theorem integrableOn_gravitationalForceX
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        p.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, _⟩
  refine Problem4158.cart_integrableOn_component hR
    (fun v => v 0 / ‖v - Problem4158.cartToEuc (0, 0, a)‖ ^ 3)
    (integrableOn_gravitationalForceX_euclidean hR hP0 hP1) _ (fun p => ?_)
  rcases Problem4158.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, _, _⟩
  dsimp only
  rw [hp0, Problem4158.cart_dist_axial]

/-- Integrability of the Cartesian `Y`-component kernel
`p.2.1 / (√(p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3` on `{ξ² + η² + ζ² ≤ R²}`. -/
public theorem integrableOn_gravitationalForceY
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        p.2.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, _⟩
  refine Problem4158.cart_integrableOn_component hR
    (fun v => v 1 / ‖v - Problem4158.cartToEuc (0, 0, a)‖ ^ 3)
    (integrableOn_gravitationalForceY_euclidean hR hP0 hP1) _ (fun p => ?_)
  rcases Problem4158.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, hp1, _⟩
  dsimp only
  rw [hp1, Problem4158.cart_dist_axial]

/-- Integrability of the Cartesian `Z`-component kernel
`(p.2.2 - a) / (√(p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3` on `{ξ² + η² + ζ² ≤ R²}`. -/
public theorem integrableOn_gravitationalForceZ
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        (p.2.2 - a) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, _⟩
  refine Problem4158.cart_integrableOn_component hR
    (fun v => (v 2 - Problem4158.cartToEuc (0, 0, a) 2) /
      ‖v - Problem4158.cartToEuc (0, 0, a)‖ ^ 3)
    (integrableOn_gravitationalForceZ_euclidean hR hP0 hP1) _ (fun p => ?_)
  rcases Problem4158.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, _, hp2⟩
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨_, _, ha2⟩
  dsimp only
  rw [hp2, ha2, Problem4158.cart_dist_axial]

/-- Demidovich Problem 4158 (Cartesian `X`-component):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∭_{V(R)} ξ / (√(ξ² + η² + (ζ - a)²))³ dξ dη dζ = 0`. -/
public theorem gravitationalForceX
    {R : ℝ} (hR : 0 < R) (G m M a : ℝ) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
          p.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3 = 0 := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, _⟩
  rw [Problem4158.cart_integral_bridge hR
    (fun v => v 0 / ‖v - Problem4158.cartToEuc (0, 0, a)‖ ^ 3) _ (fun p => by
      rcases Problem4158.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, _, _⟩
      dsimp only
      rw [hp0, Problem4158.cart_dist_axial])]
  exact gravitationalForceX_euclidean hR G m M hP0 hP1

/-- Demidovich Problem 4158 (Cartesian `Y`-component):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∭_{V(R)} η / (√(ξ² + η² + (ζ - a)²))³ dξ dη dζ = 0`. -/
public theorem gravitationalForceY
    {R : ℝ} (hR : 0 < R) (G m M a : ℝ) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
          p.2.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3 = 0 := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, _⟩
  rw [Problem4158.cart_integral_bridge hR
    (fun v => v 1 / ‖v - Problem4158.cartToEuc (0, 0, a)‖ ^ 3) _ (fun p => by
      rcases Problem4158.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, hp1, _⟩
      dsimp only
      rw [hp1, Problem4158.cart_dist_axial])]
  exact gravitationalForceY_euclidean hR G m M hP0 hP1

private lemma Problem4158.cart_Z_integral_eq {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
        (p.2.2 - a) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3) =
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        (v 2 - Problem4158.cartToEuc (0, 0, a) 2) /
          ‖v - Problem4158.cartToEuc (0, 0, a)‖ ^ 3 := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨_, _, ha2⟩
  exact Problem4158.cart_integral_bridge hR _ _ (fun p => by
    rcases Problem4158.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, _, hp2⟩
    dsimp only
    rw [hp2, ha2, Problem4158.cart_dist_axial])

/-- Demidovich Problem 4158 (Cartesian `Z`-component, inside `|a| ≤ R`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∭_{V(R)} (ζ - a) / r³ = -(G * m * M * a / R ^ 3)`. -/
public theorem gravitationalForceZ_inside
    {R G m M a : ℝ} (hR : 0 < R) (ha : |a| ≤ R) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
          (p.2.2 - a) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3 =
      -(G * m * M * a / R ^ 3) := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, hP2⟩
  rw [Problem4158.cart_Z_integral_eq hR a,
    gravitationalForceZ_inside_euclidean hR hP0 hP1 (by rwa [hP2]), hP2]

/-- Demidovich Problem 4158 (Cartesian `Z`-component, outside `R < |a|`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∭_{V(R)} (ζ - a) / r³ = -(G * m * M * a / |a| ^ 3)`. -/
public theorem gravitationalForceZ_outside
    {R G m M a : ℝ} (hR : 0 < R) (ha : R < |a|) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
          (p.2.2 - a) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3 =
      -(G * m * M * a / |a| ^ 3) := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, hP2⟩
  rw [Problem4158.cart_Z_integral_eq hR a,
    gravitationalForceZ_outside_euclidean hR hP0 hP1 (by rwa [hP2]), hP2]

/-- Demidovich Problem 4158 (Cartesian `Z`-component, above `R < a`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∭_{V(R)} (ζ - a) / r³ = -(G * m * M / a ^ 2)`. -/
public theorem gravitationalForceZ_above
    {R G m M a : ℝ} (hR : 0 < R) (ha : R < a) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
          (p.2.2 - a) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3 =
      -(G * m * M / a ^ 2) := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, hP2⟩
  rw [Problem4158.cart_Z_integral_eq hR a,
    gravitationalForceZ_above_euclidean hR hP0 hP1 (by rwa [hP2]), hP2]

/-- Demidovich Problem 4158 (Cartesian `Z`-component, below `a < -R`):
`G * m * (3 * M / (4 * π * R ^ 3)) * ∭_{V(R)} (ζ - a) / r³ = G * m * M / a ^ 2`. -/
public theorem gravitationalForceZ_below
    {R G m M a : ℝ} (hR : 0 < R) (ha : a < -R) :
    G * m * (3 * M / (4 * Real.pi * R ^ 3)) *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
          (p.2.2 - a) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - a) ^ 2)) ^ 3 =
      G * m * M / a ^ 2 := by
  rcases Problem4158.cartToEuc_coords 0 0 a with ⟨hP0, hP1, hP2⟩
  rw [Problem4158.cart_Z_integral_eq hR a,
    gravitationalForceZ_below_euclidean hR hP0 hP1 (by rwa [hP2]), hP2]

