/-
Problem: Demidovich Problem 4160 (PDF p. 314 / book p. 302, last problem of §8)
Find the Newtonian gravitational attraction force (X, Y, Z) exerted by the homogeneous spherical
sector (球锥体) of radius R > 0, constant density ρ₀ ∈ ℝ, and axial cross-section opening angle
2 α (0 ≤ α ≤ π), placed with its vertex at O(0, 0, 0) and symmetry axis along the positive
Oζ-axis:
  V(R, α) : ξ² + η² + ζ² ≤ R², cos α · √(ξ² + η² + ζ²) ≤ ζ   (0 < R, 0 ≤ α ≤ π)
acting on a unit point mass (m = 1) at O(0, 0, 0), with gravitational constant G ∈ ℝ:
  X = G ρ₀ ∭_{V(R, α)} (ξ / (ξ² + η² + ζ²)^(3/2)) dξ dη dζ = 0
  Y = G ρ₀ ∭_{V(R, α)} (η / (ξ² + η² + ζ²)^(3/2)) dξ dη dζ = 0
  Z = G ρ₀ ∭_{V(R, α)} (ζ / (ξ² + η² + ζ²)^(3/2)) dξ dη dζ = π G ρ₀ R sin² α.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4160 — Gravitational Force of a Homogeneous Spherical Sector

Formalization of the gravitational attraction force `(X, Y, Z)` of a homogeneous spherical sector
`V(R, α) : ξ² + η² + ζ² ≤ R² ∧ cos α · √(ξ² + η² + ζ²) ≤ ζ` (`0 < R`, `0 ≤ α ≤ π`) of constant
density `ρ₀ : ℝ` acting on a unit point mass (`m = 1`) at its vertex `O = (0, 0, 0)` via:
1. `IntegrableOn` for `X`, `Y`, `Z` on `V(R, α) ⊆ Metric.closedBall 0 R` using the cylindrical
   `2 / ϱ` slice bound and 2D polar coordinates in `ℝ≥0∞` (`lintegral_comp_polarCoord_symm`).
2. Odd reflection symmetry (`ξ ↦ -ξ`, `η ↦ -η`) giving `X = 0` and `Y = 0`.
3. For `0 ≤ α ≤ π / 2`: `ℝ≥0∞` Tonelli slicing `ζ ∈ (0, R]` into cone (`0 < ζ ≤ R cos α`) and
   spherical cap (`R cos α < ζ ≤ R`) horizontal disks, 2D polar radial FTC, and outer `ζ`
   integration yielding `π R sin² α`.
4. For `π / 2 < α ≤ π`: decomposing `Metric.closedBall 0 R` (up to the measure-zero cone boundary)
   into `V(R, α)` and a reflected complementary sector of half-angle `π - α < π / 2`, using odd
   `ζ`-symmetry of the closed ball to deduce `π R sin² α`.
5. Both Euclidean (`EuclideanSpace ℝ (Fin 3)`) and Cartesian (`ℝ × ℝ × ℝ`) theorems.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set
open scoped ENNReal

namespace Problem4160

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

private lemma eucToSlice_symm_coords (z x y : ℝ) :
    eucToSlice.symm (z, (x, y)) 0 = x ∧
      eucToSlice.symm (z, (x, y)) 1 = y ∧
      eucToSlice.symm (z, (x, y)) 2 = z := by
  have h := eucToSlice_apply (eucToSlice.symm (z, (x, y)))
  rw [eucToSlice.apply_symm_apply] at h
  rcases Prod.ext_iff.mp h with ⟨hz, hxy⟩
  rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
  exact ⟨hx.symm, hy.symm, hz.symm⟩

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

private def disk (r : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}

private lemma measurableSet_disk (r : ℝ) : MeasurableSet (disk r) :=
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
      (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
        -Real.sqrt (R ^ 2 - (p.1.1 ^ 2 + p.1.2 ^ 2)))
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
      exact (sq_le_sq₀ (abs_nonneg ζ) (Real.sqrt_nonneg _)).mpr habs
    linarith

private def sectorEuc (R α : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2}

private def sectorCart (R α : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
    Real.cos α * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.2}

private lemma measurableSet_sectorEuc (R α : ℝ) : MeasurableSet (sectorEuc R α) :=
  ((isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_const.mul continuous_norm)
      (EuclideanSpace.proj (2 : Fin 3)).continuous)).measurableSet

private lemma sectorEuc_subset_closedBall (R α : ℝ) :
    sectorEuc R α ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
  fun _ hv => Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hv.1)

/-! ### Step 1: Absolute Integrability (`IntegrableOn`) on Ball and Sector -/

private lemma integral_inv_r_pow_three_half_le {ϱ : ℝ} (hϱ : 0 < ϱ) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ ζ in Set.Icc (-s) s,
        ENNReal.ofReal (ϱ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3)) ≤
      ENNReal.ofReal (2 / ϱ) := by
  let f : ℝ → ℝ := fun ζ => ϱ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3
  let G : ℝ → ℝ := fun ζ => ζ / (ϱ * Real.sqrt (ϱ ^ 2 + ζ ^ 2))
  have hcont : Continuous f := by
    refine continuous_const.div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + ζ ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv : ∀ ζ ∈ Set.uIcc (-s) s, HasDerivAt G (f ζ) ζ := by
    intro ζ _
    have hw_pos : 0 < ϱ ^ 2 + ζ ^ 2 := by positivity
    have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + ζ ^ 2) := Real.sqrt_pos.mpr hw_pos
    have hs2 : Real.sqrt (ϱ ^ 2 + ζ ^ 2) ^ 2 = ϱ ^ 2 + ζ ^ 2 := Real.sq_sqrt hw_pos.le
    have hu : HasDerivAt (fun t : ℝ => t) 1 ζ := hasDerivAt_id ζ
    have hw : HasDerivAt (fun t : ℝ => ϱ ^ 2 + t ^ 2) (2 * ζ) ζ := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ζ) ζ := by
        simpa using hasDerivAt_pow 2 ζ
      simpa using (hasDerivAt_const ζ (ϱ ^ 2)).fun_add hsq
    have hden : HasDerivAt (fun t : ℝ => ϱ * Real.sqrt (ϱ ^ 2 + t ^ 2))
        (ϱ * (2 * ζ / (2 * Real.sqrt (ϱ ^ 2 + ζ ^ 2)))) ζ := (hw.sqrt hw_pos.ne').const_mul ϱ
    have hdiv := hu.div hden (mul_pos hϱ hs_pos).ne'
    refine hdiv.congr_deriv ?_
    dsimp only [f]
    have hpow3 : Real.sqrt (ϱ ^ 2 + ζ ^ 2) ^ 3 =
        Real.sqrt (ϱ ^ 2 + ζ ^ 2) ^ 2 * Real.sqrt (ϱ ^ 2 + ζ ^ 2) := by ring
    rw [hpow3]
    field_simp [hϱ.ne', hs_pos.ne']
    linarith [hs2]
  have hG_bound : ∀ ζ : ℝ, |G ζ| ≤ 1 / ϱ := by
    intro ζ
    have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + ζ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hle : |ζ| ≤ Real.sqrt (ϱ ^ 2 + ζ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs ζ]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ϱ])
    dsimp only [G]
    rw [abs_div, abs_of_pos (mul_pos hϱ hs_pos), div_le_div_iff₀ (mul_pos hϱ hs_pos) hϱ]
    calc
      |ζ| * ϱ ≤ Real.sqrt (ϱ ^ 2 + ζ ^ 2) * ϱ := by gcongr
      _ = 1 * (ϱ * Real.sqrt (ϱ ^ 2 + ζ ^ 2)) := by ring
  have hint_eq : ∫ ζ in Set.Icc (-s) s, f ζ = G s - G (-s) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-s) s)]
  have hle_two : ∫ ζ in Set.Icc (-s) s, f ζ ≤ 2 / ϱ := by
    rw [hint_eq]
    have h1 : G s ≤ 1 / ϱ := (abs_le.mp (hG_bound s)).2
    have h2 : -(1 / ϱ) ≤ G (-s) := (abs_le.mp (hG_bound (-s))).1
    calc
      G s - G (-s) ≤ 1 / ϱ + 1 / ϱ := by linarith
      _ = 2 / ϱ := by ring
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (-s) s)] f := ae_of_all _ (fun _ => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hf_nn]
  exact ENNReal.ofReal_le_ofReal hle_two

private lemma hasDerivAt_neg_inv_sqrt {ϱ ζ : ℝ} (hϱ : 0 < ϱ) :
    HasDerivAt (fun t : ℝ => -(1 / Real.sqrt (ϱ ^ 2 + t ^ 2)))
      (ζ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3) ζ := by
  have hw_pos : 0 < ϱ ^ 2 + ζ ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + ζ ^ 2) := Real.sqrt_pos.mpr hw_pos
  have hw : HasDerivAt (fun t : ℝ => ϱ ^ 2 + t ^ 2) (2 * ζ) ζ := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ζ) ζ := by
      simpa using hasDerivAt_pow 2 ζ
    simpa using (hasDerivAt_const ζ (ϱ ^ 2)).fun_add hsq
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (ϱ ^ 2 + t ^ 2))
      (2 * ζ / (2 * Real.sqrt (ϱ ^ 2 + ζ ^ 2))) ζ := hw.sqrt hw_pos.ne'
  have hinv := (hasDerivAt_const ζ (-1 : ℝ)).fun_div hs hs_pos.ne'
  have hpow3 : Real.sqrt (ϱ ^ 2 + ζ ^ 2) ^ 3 =
      Real.sqrt (ϱ ^ 2 + ζ ^ 2) ^ 2 * Real.sqrt (ϱ ^ 2 + ζ ^ 2) := by ring
  simpa only [neg_div] using hinv.congr_deriv (by rw [hpow3]; field_simp [hs_pos.ne']; ring)

private lemma integral_abs_inv_r_pow_three_half_le {ϱ s : ℝ} (hϱ : 0 < ϱ) (hs : 0 ≤ s) :
    (∫⁻ ζ in Set.Icc (-s) s,
        ENNReal.ofReal (|ζ| / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3)) ≤
      ENNReal.ofReal (2 / ϱ) := by
  let f : ℝ → ℝ := fun ζ => |ζ| / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3
  have hcont : Continuous f := by
    refine continuous_abs.div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + ζ ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hright_congr : Set.EqOn f (fun ζ => ζ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3)
      (Set.uIcc 0 s) := by
    intro ζ hζ
    rw [Set.uIcc_of_le hs] at hζ
    dsimp only [f]
    rw [abs_of_nonneg hζ.1]
  have hleft_congr : Set.EqOn f (fun ζ => -ζ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3)
      (Set.uIcc (-s) 0) := by
    intro ζ hζ
    rw [Set.uIcc_of_le (by linarith)] at hζ
    dsimp only [f]
    rw [abs_of_nonpos hζ.2]
  have hcont_r : Continuous fun ζ : ℝ => ζ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3 := by
    refine continuous_id.div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + ζ ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv_r : ∀ ζ ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun t : ℝ => -(1 / Real.sqrt (ϱ ^ 2 + t ^ 2)))
        (ζ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3) ζ := fun ζ _ => hasDerivAt_neg_inv_sqrt hϱ
  have hderiv_l : ∀ ζ ∈ Set.uIcc (-s) 0,
      HasDerivAt (fun t : ℝ => 1 / Real.sqrt (ϱ ^ 2 + t ^ 2))
        (-ζ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3) ζ := by
    intro ζ _
    have h := (hasDerivAt_neg_inv_sqrt hϱ (ζ := ζ)).fun_neg
    have h' : HasDerivAt (fun t : ℝ => 1 / Real.sqrt (ϱ ^ 2 + t ^ 2))
        (-(ζ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3)) ζ := by
      simpa only [neg_neg] using h
    refine h'.congr_deriv ?_
    ring
  have hval_r : ∫ ζ in (0 : ℝ)..s, f ζ = 1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + s ^ 2) := by
    rw [intervalIntegral.integral_congr hright_congr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r (hcont_r.intervalIntegrable 0 s)]
    simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hϱ.le]
    ring
  have hval_l : ∫ ζ in (-s)..0, f ζ = 1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + s ^ 2) := by
    rw [intervalIntegral.integral_congr hleft_congr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_l
        (hcont_r.neg.congr (fun ζ => by simp [neg_div]) |>.intervalIntegrable (-s) 0)]
    simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hϱ.le, neg_sq]
  have hle : ∫ ζ in Set.Icc (-s) s, f ζ ≤ 2 / ϱ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-s) 0) (hcont.intervalIntegrable 0 s),
      hval_l, hval_r]
    have hpos : 0 ≤ 1 / Real.sqrt (ϱ ^ 2 + s ^ 2) := by positivity
    calc
      1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + s ^ 2) + (1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + s ^ 2))
          ≤ 1 / ϱ + 1 / ϱ := by linarith
      _ = 2 / ϱ := by ring
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (-s) s)] f := ae_of_all _ (fun _ => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hf_nn]
  exact ENNReal.ofReal_le_ofReal hle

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
  have hpol_le : (∫⁻ q : ℝ × ℝ, I q) ≤ ∫⁻ p in B_pol, ENNReal.ofReal 2 := by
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
            dsimp only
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

private lemma norm_eucToDiskZ (q : ℝ × ℝ) (ζ : ℝ) :
    ‖eucToDiskZ.symm (q, ζ)‖ = Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + ζ ^ 2) := by
  rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨h0, h1, h2⟩
  rw [norm_euc, h0, h1, h2]

private lemma integrableOn_ball_xy_helper {R : ℝ} (hR : 0 < R) (k : Fin 2) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc / ‖v‖ ^ 3)
      (Metric.closedBall 0 R) := by
  have hf_meas : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc / ‖v‖ ^ 3 := by
    have hcoord : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc :=
      (EuclideanSpace.proj k.castSucc).continuous.measurable
    exact hcoord.div (continuous_norm.pow 3).measurable
  refine integrableOn_ball_of_slice_bound hR hf_meas (fun q _ hq_pos => ?_)
  let ϱ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hϱ : 0 < ϱ := Real.sqrt_pos.mpr hq_pos
  have hϱ_sq : ϱ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq_pos.le
  have hcoord_le : ∀ ζ : ℝ, ‖eucToDiskZ.symm (q, ζ) k.castSucc‖ ≤ ϱ := by
    intro ζ
    rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨h0, h1, _⟩
    fin_cases k
    · change ‖eucToDiskZ.symm (q, ζ) 0‖ ≤ ϱ
      rw [h0, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs q.1]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg q.2))
    · change ‖eucToDiskZ.symm (q, ζ) 1‖ ≤ ϱ
      rw [h1, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs q.2]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg q.1))
  calc
    (∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
        ENNReal.ofReal ‖eucToDiskZ.symm (q, ζ) k.castSucc / ‖eucToDiskZ.symm (q, ζ)‖ ^ 3‖)
        ≤ ∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
            ENNReal.ofReal (ϱ / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ (fun ζ _ => ?_))
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_div, norm_pow, norm_norm, norm_eucToDiskZ q ζ, hϱ_sq]
          exact div_le_div_of_nonneg_right (hcoord_le ζ) (pow_nonneg (Real.sqrt_nonneg _) 3)
    _ ≤ ENNReal.ofReal (2 / ϱ) :=
          integral_inv_r_pow_three_half_le hϱ (zMax R q) (Real.sqrt_nonneg _)

private lemma integrableOn_ball_z_helper {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3)
      (Metric.closedBall 0 R) := by
  have hcoord : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  have hf_meas : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3 :=
    hcoord.div (continuous_norm.pow 3).measurable
  refine integrableOn_ball_of_slice_bound hR hf_meas (fun q _ hq_pos => ?_)
  let ϱ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hϱ : 0 < ϱ := Real.sqrt_pos.mpr hq_pos
  have hϱ_sq : ϱ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq_pos.le
  calc
    (∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
        ENNReal.ofReal ‖eucToDiskZ.symm (q, ζ) 2 / ‖eucToDiskZ.symm (q, ζ)‖ ^ 3‖)
        = ∫⁻ ζ in Set.Icc (-zMax R q) (zMax R q),
            ENNReal.ofReal (|ζ| / (Real.sqrt (ϱ ^ 2 + ζ ^ 2)) ^ 3) := by
          refine setLIntegral_congr_fun measurableSet_Icc (fun ζ _ => ?_)
          rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨_, _, h2⟩
          rw [norm_div, norm_pow, norm_norm, h2, Real.norm_eq_abs, norm_eucToDiskZ q ζ, hϱ_sq]
    _ ≤ ENNReal.ofReal (2 / ϱ) :=
          integral_abs_inv_r_pow_three_half_le hϱ (Real.sqrt_nonneg _)

/-! ### Step 2: `X = 0` and `Y = 0` (and Full Ball `Z = 0`) by Odd Symmetry -/

private noncomputable def flipX : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (eucToDiskZ.trans (((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)).prodCongr
    (MeasurableEquiv.refl ℝ))).trans eucToDiskZ.symm

private noncomputable def flipY : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (eucToDiskZ.trans (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).prodCongr
    (MeasurableEquiv.refl ℝ))).trans eucToDiskZ.symm

private noncomputable def flipZ : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (eucToDiskZ.trans (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.refl ℝ)).prodCongr
    (MeasurableEquiv.neg ℝ))).trans eucToDiskZ.symm

private lemma mp_flipX : MeasurePreserving flipX volume volume :=
  mp_eucToDiskZ.symm.comp
    ((((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).prod
      (MeasurePreserving.id volume)).comp mp_eucToDiskZ)

private lemma mp_flipY : MeasurePreserving flipY volume volume :=
  mp_eucToDiskZ.symm.comp
    ((((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).prod
      (MeasurePreserving.id volume)).comp mp_eucToDiskZ)

private lemma mp_flipZ : MeasurePreserving flipZ volume volume :=
  mp_eucToDiskZ.symm.comp
    ((((MeasurePreserving.id volume).prod (MeasurePreserving.id volume)).prod
      (Measure.measurePreserving_neg volume)).comp mp_eucToDiskZ)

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

private lemma flipZ_coords (v : EuclideanSpace ℝ (Fin 3)) :
    flipZ v 0 = v 0 ∧ flipZ v 1 = v 1 ∧ flipZ v 2 = -v 2 := by
  have h : flipZ v = eucToDiskZ.symm ((v 0, v 1), -v 2) := by
    change eucToDiskZ.symm (((eucToDiskZ v).1.1, (eucToDiskZ v).1.2), -(eucToDiskZ v).2) = _
    rw [eucToDiskZ_apply]
  rw [h]
  exact eucToDiskZ_symm_coords (v 0) (v 1) (-v 2)

private lemma flipZ_norm (v : EuclideanSpace ℝ (Fin 3)) : ‖flipZ v‖ = ‖v‖ := by
  rcases flipZ_coords v with ⟨h0, h1, h2⟩
  rw [norm_euc, norm_euc, h0, h1, h2, neg_sq]

private lemma integral_X_eq_zero (R α : ℝ) :
    ∫ v in sectorEuc R α, v 0 / ‖v‖ ^ 3 = 0 := by
  have hpre : flipX ⁻¹' sectorEuc R α = sectorEuc R α := by
    ext v
    rcases flipX_coords v with ⟨h0, h1, h2⟩
    have hnorm : ‖flipX v‖ = ‖v‖ := by rw [norm_euc, norm_euc, h0, h1, h2, neg_sq]
    simp only [Set.mem_preimage, sectorEuc, Set.mem_ofPred_eq, hnorm, h2]
  have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3), flipX v 0 / ‖flipX v‖ ^ 3 = -(v 0 / ‖v‖ ^ 3) := by
    intro v
    rcases flipX_coords v with ⟨h0, h1, h2⟩
    have hnorm : ‖flipX v‖ = ‖v‖ := by rw [norm_euc, norm_euc, h0, h1, h2, neg_sq]
    rw [h0, hnorm, neg_div]
  have heq : ∫ v in sectorEuc R α, v 0 / ‖v‖ ^ 3 = - ∫ v in sectorEuc R α, v 0 / ‖v‖ ^ 3 := by
    calc
      ∫ v in sectorEuc R α, v 0 / ‖v‖ ^ 3
          = ∫ v in flipX ⁻¹' sectorEuc R α, flipX v 0 / ‖flipX v‖ ^ 3 :=
            (mp_flipX.setIntegral_preimage_emb flipX.measurableEmbedding
              (fun v => v 0 / ‖v‖ ^ 3) (sectorEuc R α)).symm
      _ = ∫ v in sectorEuc R α, -(v 0 / ‖v‖ ^ 3) := by
            rw [hpre]
            simp_rw [hcongr]
      _ = - ∫ v in sectorEuc R α, v 0 / ‖v‖ ^ 3 := integral_neg _
  linarith

private lemma integral_Y_eq_zero (R α : ℝ) :
    ∫ v in sectorEuc R α, v 1 / ‖v‖ ^ 3 = 0 := by
  have hpre : flipY ⁻¹' sectorEuc R α = sectorEuc R α := by
    ext v
    rcases flipY_coords v with ⟨h0, h1, h2⟩
    have hnorm : ‖flipY v‖ = ‖v‖ := by rw [norm_euc, norm_euc, h0, h1, h2, neg_sq]
    simp only [Set.mem_preimage, sectorEuc, Set.mem_ofPred_eq, hnorm, h2]
  have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3), flipY v 1 / ‖flipY v‖ ^ 3 = -(v 1 / ‖v‖ ^ 3) := by
    intro v
    rcases flipY_coords v with ⟨h0, h1, h2⟩
    have hnorm : ‖flipY v‖ = ‖v‖ := by rw [norm_euc, norm_euc, h0, h1, h2, neg_sq]
    rw [h1, hnorm, neg_div]
  have heq : ∫ v in sectorEuc R α, v 1 / ‖v‖ ^ 3 = - ∫ v in sectorEuc R α, v 1 / ‖v‖ ^ 3 := by
    calc
      ∫ v in sectorEuc R α, v 1 / ‖v‖ ^ 3
          = ∫ v in flipY ⁻¹' sectorEuc R α, flipY v 1 / ‖flipY v‖ ^ 3 :=
            (mp_flipY.setIntegral_preimage_emb flipY.measurableEmbedding
              (fun v => v 1 / ‖v‖ ^ 3) (sectorEuc R α)).symm
      _ = ∫ v in sectorEuc R α, -(v 1 / ‖v‖ ^ 3) := by
            rw [hpre]
            simp_rw [hcongr]
      _ = - ∫ v in sectorEuc R α, v 1 / ‖v‖ ^ 3 := integral_neg _
  linarith

private lemma integral_ball_Z_eq_zero (R : ℝ) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 2 / ‖v‖ ^ 3 = 0 := by
  have hpre : flipZ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    ext v
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, flipZ_norm]
  have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3), flipZ v 2 / ‖flipZ v‖ ^ 3 = -(v 2 / ‖v‖ ^ 3) := by
    intro v
    rcases flipZ_coords v with ⟨_, _, h2⟩
    rw [h2, flipZ_norm, neg_div]
  have heq : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 2 / ‖v‖ ^ 3 =
      - ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 2 / ‖v‖ ^ 3 := by
    calc
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 2 / ‖v‖ ^ 3
          = ∫ v in flipZ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
              flipZ v 2 / ‖flipZ v‖ ^ 3 :=
            (mp_flipZ.setIntegral_preimage_emb flipZ.measurableEmbedding
              (fun v => v 2 / ‖v‖ ^ 3) (Metric.closedBall 0 R)).symm
      _ = ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, -(v 2 / ‖v‖ ^ 3) := by
            rw [hpre]
            simp_rw [hcongr]
      _ = - ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, v 2 / ‖v‖ ^ 3 :=
            integral_neg _
  linarith

/-! ### Step 3: `Z` for `0 ≤ α ≤ π / 2` via Cone + Spherical-Cap Cylindrical Split -/

private noncomputable def rMax (R α ζ : ℝ) : ℝ :=
  if ζ ≤ R * Real.cos α then ζ * Real.tan α else Real.sqrt (R ^ 2 - ζ ^ 2)

private lemma rMax_nonneg {R α ζ : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ Real.pi / 2)
    (hζ : 0 < ζ) : 0 ≤ rMax R α ζ := by
  dsimp only [rMax]
  split_ifs
  · have htan : 0 ≤ Real.tan α := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα0 hα2
    exact mul_nonneg hζ.le htan
  · exact Real.sqrt_nonneg _

private lemma rMax_mem_iff {R α ζ r2 : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α) (hα2 : α ≤ Real.pi / 2)
    (hζ : 0 < ζ) (hζR : ζ ≤ R) (hr2 : 0 ≤ r2) :
    (r2 + ζ ^ 2 ≤ R ^ 2 ∧ Real.cos α * Real.sqrt (r2 + ζ ^ 2) ≤ ζ) ↔ r2 ≤ rMax R α ζ ^ 2 := by
  have hc_nn : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα2⟩
  have hs_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  dsimp only [rMax]
  split_ifs with hζc
  · have hc_pos : 0 < Real.cos α := by
      by_contra h
      have hc_le : Real.cos α ≤ 0 := not_lt.mp h
      linarith [mul_nonpos_of_nonneg_of_nonpos hR.le hc_le]
    have htan_eq : Real.tan α = Real.sin α / Real.cos α := Real.tan_eq_sin_div_cos α
    have hsq_rad : (ζ * Real.tan α) ^ 2 + ζ ^ 2 = (ζ / Real.cos α) ^ 2 := by
      rw [htan_eq]
      have hsc := Real.sin_sq_add_cos_sq α
      field_simp [hc_pos.ne']
      nlinarith [hsc]
    constructor
    · rintro ⟨_, hcone⟩
      have hsq : (Real.cos α * Real.sqrt (r2 + ζ ^ 2)) ^ 2 ≤ ζ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg hc_nn (Real.sqrt_nonneg _)) hζ.le).mpr hcone
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have h1 : Real.cos α ^ 2 * r2 ≤ ζ ^ 2 * Real.sin α ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq α]
      rw [htan_eq, mul_div_assoc', div_pow]
      exact (le_div_iff₀ (sq_pos_of_pos hc_pos)).mpr (by linarith)
    · intro hle
      have htot : r2 + ζ ^ 2 ≤ (ζ / Real.cos α) ^ 2 := by linarith
      have hratio : ζ / Real.cos α ≤ R := (div_le_iff₀ hc_pos).mpr hζc
      have hRsq : (ζ / Real.cos α) ^ 2 ≤ R ^ 2 :=
        (sq_le_sq₀ (div_nonneg hζ.le hc_pos.le) hR.le).mpr hratio
      refine ⟨by linarith, ?_⟩
      have hsq_le : Real.cos α ^ 2 * (r2 + ζ ^ 2) ≤ ζ ^ 2 := by
        have := mul_le_mul_of_nonneg_left htot (sq_nonneg (Real.cos α))
        have hcalc : Real.cos α ^ 2 * (ζ / Real.cos α) ^ 2 = ζ ^ 2 := by
          field_simp [hc_pos.ne']
        linarith
      rw [← Real.sq_sqrt (by positivity : 0 ≤ r2 + ζ ^ 2), ← mul_pow] at hsq_le
      exact (sq_le_sq₀ (mul_nonneg hc_nn (Real.sqrt_nonneg _)) hζ.le).mp hsq_le
  · have hsub : 0 ≤ R ^ 2 - ζ ^ 2 := by nlinarith
    rw [Real.sq_sqrt hsub]
    constructor
    · rintro ⟨hle, _⟩
      linarith
    · intro hle
      have hsum : r2 + ζ ^ 2 ≤ R ^ 2 := by linarith
      refine ⟨hsum, ?_⟩
      have hrt : Real.sqrt (r2 + ζ ^ 2) ≤ R := by
        calc
          Real.sqrt (r2 + ζ ^ 2) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hsum
          _ = R := Real.sqrt_sq hR.le
      have hmul : Real.cos α * Real.sqrt (r2 + ζ ^ 2) ≤ R * Real.cos α := by
        calc
          Real.cos α * Real.sqrt (r2 + ζ ^ 2) ≤ Real.cos α * R :=
            mul_le_mul_of_nonneg_left hrt hc_nn
          _ = R * Real.cos α := mul_comm _ _
      exact hmul.trans (not_le.mp hζc).le

private noncomputable def diskForceZ (R α ζ : ℝ) : ℝ :=
  if ζ ≤ R * Real.cos α then 2 * Real.pi * (1 - Real.cos α)
  else 2 * Real.pi * (1 - ζ / R)

private lemma disk_force_z_lintegral {ζ s : ℝ} (hζ : 0 < ζ) (hs : 0 ≤ s) :
    (∫⁻ q in disk s, ENNReal.ofReal (ζ / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + ζ ^ 2)) ^ 3)) =
      ENNReal.ofReal (2 * Real.pi * (1 - ζ / Real.sqrt (s ^ 2 + ζ ^ 2))) := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (ζ / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + ζ ^ 2)) ^ 3)
  let B_pol : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) s ×ˢ Set.Ioo (-Real.pi) Real.pi
  let radf : ℝ → ℝ := fun r => r * ζ / (Real.sqrt (r ^ 2 + ζ ^ 2)) ^ 3
  let radF : ℝ → ℝ := fun r => -(ζ / Real.sqrt (r ^ 2 + ζ ^ 2))
  have hB_meas : MeasurableSet B_pol := measurableSet_Ioc.prod measurableSet_Ioo
  have hB_sub : B_pol ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
  have hradf_cont : Continuous radf := by
    refine (continuous_id.mul continuous_const).div ?_ (fun r => ?_)
    · exact ((by fun_prop : Continuous fun r : ℝ => Real.sqrt (r ^ 2 + ζ ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrad_int : ∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (radf r) =
      ENNReal.ofReal (1 - ζ / Real.sqrt (s ^ 2 + ζ ^ 2)) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) s)] radf := by
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => ?_)
      have hr0 : 0 ≤ r := hr.1.le
      dsimp only [radf]
      positivity
    have hint_on : IntegrableOn radf (Set.Ioc (0 : ℝ) s) :=
      hradf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) s, HasDerivAt radF (radf r) r := by
      intro r _
      have hw_pos : 0 < r ^ 2 + ζ ^ 2 := by positivity
      have hs_pos : 0 < Real.sqrt (r ^ 2 + ζ ^ 2) := Real.sqrt_pos.mpr hw_pos
      have hw : HasDerivAt (fun t : ℝ => t ^ 2 + ζ ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (ζ ^ 2)
      have hdiv := (hasDerivAt_const r (-ζ)).fun_div (hw.sqrt hw_pos.ne') hs_pos.ne'
      have hpow3 : Real.sqrt (r ^ 2 + ζ ^ 2) ^ 3 =
          Real.sqrt (r ^ 2 + ζ ^ 2) ^ 2 * Real.sqrt (r ^ 2 + ζ ^ 2) := by ring
      have hradF' : HasDerivAt radF
          ((0 * Real.sqrt (r ^ 2 + ζ ^ 2) - -ζ * (2 * r / (2 * Real.sqrt (r ^ 2 + ζ ^ 2)))) /
            Real.sqrt (r ^ 2 + ζ ^ 2) ^ 2) r := by
        simpa only [radF, neg_div] using hdiv
      refine hradF'.congr_deriv ?_
      dsimp only [radf]
      rw [hpow3]
      field_simp [hs_pos.ne']
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hradf_cont.intervalIntegrable 0 s)]
    dsimp only [radF]
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hζ.le, div_self hζ.ne']
    congr 1
    ring
  have hpol : (∫⁻ q in disk s, F q) =
      ∫⁻ p in B_pol, ENNReal.ofReal (radf p.1) := by
    rw [← lintegral_indicator (measurableSet_disk s) F, ← lintegral_comp_polarCoord_symm]
    calc
      (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • (disk s).indicator F (polarCoord.symm p))
          = ∫⁻ p in polarCoord.target, B_pol.indicator (fun p => ENNReal.ofReal (radf p.1)) p := by
            refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
            rintro ⟨ϱ, φ⟩ hp
            rw [polarCoord_target, Set.mem_prod] at hp
            have hϱ_pos : 0 < ϱ := hp.1
            have hsq : (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 = ϱ ^ 2 := by
              calc
                (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 =
                    ϱ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
                _ = ϱ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hmem_iff : polarCoord.symm (ϱ, φ) ∈ disk s ↔ (ϱ, φ) ∈ B_pol := by
              simp only [disk, B_pol, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod,
                Set.mem_Ioc, hϱ_pos, true_and, hp.2, and_true, hsq]
              rw [sq_le_sq₀ hϱ_pos.le hs]
            dsimp only
            by_cases hmem : (ϱ, φ) ∈ B_pol
            · have hmemD : polarCoord.symm (ϱ, φ) ∈ disk s := hmem_iff.mpr hmem
              rw [Set.indicator_of_mem hmemD, Set.indicator_of_mem hmem, smul_eq_mul]
              dsimp only [F, radf]
              rw [polarCoord_symm_apply]
              dsimp only
              rw [hsq, ← ENNReal.ofReal_mul hϱ_pos.le, mul_div_assoc']
            · have hnotD : polarCoord.symm (ϱ, φ) ∉ disk s := fun hm => hmem (hmem_iff.mp hm)
              rw [Set.indicator_of_notMem hnotD, Set.indicator_of_notMem hmem, smul_zero]
      _ = ∫⁻ p in B_pol ∩ polarCoord.target, ENNReal.ofReal (radf p.1) :=
            setLIntegral_indicator hB_meas _
      _ = ∫⁻ p in B_pol, ENNReal.ofReal (radf p.1) := by rw [Set.inter_eq_left.mpr hB_sub]
  have hprod_meas :
      Measurable fun p : ℝ × ℝ => B_pol.indicator (fun p => ENNReal.ofReal (radf p.1)) p :=
    (ENNReal.measurable_ofReal.comp (hradf_cont.measurable.comp measurable_fst)).indicator hB_meas
  calc
    (∫⁻ q in disk s, F q)
        = ∫⁻ p in B_pol, ENNReal.ofReal (radf p.1) := hpol
    _ = ∫⁻ p, B_pol.indicator (fun p => ENNReal.ofReal (radf p.1)) p :=
          (lintegral_indicator hB_meas _).symm
    _ = ∫⁻ ϱ, ∫⁻ _φ, B_pol.indicator (fun p => ENNReal.ofReal (radf p.1)) (ϱ, _φ) :=
          lintegral_prod _ hprod_meas.aemeasurable
    _ = ∫⁻ ϱ, (Set.Ioc (0 : ℝ) s).indicator
          (fun ϱ => ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (radf ϱ)) ϱ := by
          refine lintegral_congr (fun ϱ => ?_)
          by_cases hϱ : ϱ ∈ Set.Ioc (0 : ℝ) s
          · rw [Set.indicator_of_mem hϱ]
            have hcongr : (fun φ : ℝ =>
                B_pol.indicator (fun p => ENNReal.ofReal (radf p.1)) (ϱ, φ)) =
                (Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => ENNReal.ofReal (radf ϱ)) := by
              ext φ
              by_cases hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi
              · rw [Set.indicator_of_mem (show (ϱ, φ) ∈ B_pol from ⟨hϱ, hφ⟩),
                  Set.indicator_of_mem hφ]
              · rw [Set.indicator_of_notMem (fun hm : (ϱ, φ) ∈ B_pol => hφ hm.2),
                  Set.indicator_of_notMem hφ]
            rw [hcongr, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
              Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]
          · rw [Set.indicator_of_notMem hϱ]
            have hzero : (fun φ : ℝ =>
                B_pol.indicator (fun p => ENNReal.ofReal (radf p.1)) (ϱ, φ)) = fun _ => 0 := by
              ext φ
              exact Set.indicator_of_notMem (fun hm : (ϱ, φ) ∈ B_pol => hϱ hm.1) _
            rw [hzero, lintegral_zero]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ ϱ in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (radf ϱ) := by
          rw [lintegral_indicator measurableSet_Ioc,
            lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi)) _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 - ζ / Real.sqrt (s ^ 2 + ζ ^ 2)) := by
          rw [hrad_int]
    _ = ENNReal.ofReal (2 * Real.pi * (1 - ζ / Real.sqrt (s ^ 2 + ζ ^ 2))) :=
          (ENNReal.ofReal_mul (by positivity)).symm

private lemma disk_force_z_rMax {R α ζ : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α) (hα2 : α ≤ Real.pi / 2)
    (hζ : 0 < ζ) (hζR : ζ ≤ R) :
    (∫⁻ q in disk (rMax R α ζ),
        ENNReal.ofReal (ζ / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + ζ ^ 2)) ^ 3)) =
      ENNReal.ofReal (diskForceZ R α ζ) := by
  rw [disk_force_z_lintegral hζ (rMax_nonneg hα0 hα2 hζ)]
  congr 1
  dsimp only [rMax, diskForceZ]
  split_ifs with hζc
  · have hc_pos : 0 < Real.cos α := by
      by_contra h
      have hc_le : Real.cos α ≤ 0 := not_lt.mp h
      linarith [mul_nonpos_of_nonneg_of_nonpos hR.le hc_le]
    have hsq_rad : (ζ * Real.tan α) ^ 2 + ζ ^ 2 = (ζ / Real.cos α) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq α
      field_simp [hc_pos.ne']
      nlinarith [hsc]
    rw [hsq_rad, Real.sqrt_sq (div_nonneg hζ.le hc_pos.le)]
    field_simp [hζ.ne', hc_pos.ne']
  · have hsub : 0 ≤ R ^ 2 - ζ ^ 2 := by nlinarith
    have hadd : Real.sqrt (R ^ 2 - ζ ^ 2) ^ 2 + ζ ^ 2 = R ^ 2 := by
      rw [Real.sq_sqrt hsub]
      ring
    rw [hadd, Real.sqrt_sq hR.le]

private lemma outer_diskForceZ_lintegral {R α : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α)
    (hα2 : α ≤ Real.pi / 2) :
    (∫⁻ ζ in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (diskForceZ R α ζ)) =
      ENNReal.ofReal (Real.pi * R * Real.sin α ^ 2) := by
  let c : ℝ := R * Real.cos α
  have hc_nn : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα2⟩
  have hc0 : 0 ≤ c := mul_nonneg hR.le hc_nn
  have hcR : c ≤ R := mul_le_of_le_one_right hR.le (Real.cos_le_one α)
  have hU : Set.Ioc (0 : ℝ) c ∪ Set.Ioc c R = Set.Ioc (0 : ℝ) R :=
    Set.Ioc_union_Ioc_eq_Ioc hc0 hcR
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioc c R) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.1.not_ge h1.2
  have hI1 : ∫⁻ ζ in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (diskForceZ R α ζ) =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos α) * c) := by
    have hcongr : Set.EqOn (fun ζ => ENNReal.ofReal (diskForceZ R α ζ))
        (fun _ => ENNReal.ofReal (2 * Real.pi * (1 - Real.cos α))) (Set.Ioc (0 : ℝ) c) := by
      intro ζ hζ
      dsimp only [diskForceZ]
      split_ifs with h
      · rfl
      · exact absurd hζ.2 h
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, Real.volume_Ioc,
      sub_zero,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one α)))]
  have hI2 : ∫⁻ ζ in Set.Ioc c R, ENNReal.ofReal (diskForceZ R α ζ) =
      ENNReal.ofReal
        (2 * Real.pi * (R - R ^ 2 / (2 * R)) - 2 * Real.pi * (c - c ^ 2 / (2 * R))) := by
    let f2 : ℝ → ℝ := fun ζ => 2 * Real.pi * (1 - ζ / R)
    let F2 : ℝ → ℝ := fun ζ => 2 * Real.pi * (ζ - ζ ^ 2 / (2 * R))
    have hcongr : Set.EqOn (fun ζ => ENNReal.ofReal (diskForceZ R α ζ))
        (fun ζ => ENNReal.ofReal (f2 ζ)) (Set.Ioc c R) := by
      intro ζ hζ
      dsimp only [diskForceZ, f2]
      split_ifs with h
      · exact absurd h (not_le.mpr hζ.1)
      · rfl
    have hf2_cont : Continuous f2 := by fun_prop
    have hf2_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc c R)] f2 := by
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun ζ hζ => ?_)
      have hratio : ζ / R ≤ 1 := (div_le_one hR).mpr hζ.2
      dsimp only [f2]
      have h1 : 0 ≤ 1 - ζ / R := by linarith
      exact mul_nonneg (by positivity) h1
    have hderiv : ∀ ζ ∈ Set.uIcc c R, HasDerivAt F2 (f2 ζ) ζ := by
      intro ζ _
      have h1 : HasDerivAt (fun t : ℝ => t) 1 ζ := hasDerivAt_id ζ
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * R)) (2 * ζ / (2 * R)) ζ := by
        simpa using (hasDerivAt_pow 2 ζ).div_const (2 * R)
      have hsub := (h1.fun_sub h2).const_mul (2 * Real.pi)
      refine hsub.congr_deriv ?_
      dsimp only [f2]
      field_simp [hR.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        (hf2_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hf2_nn,
      ← intervalIntegral.integral_of_le hcR,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf2_cont.intervalIntegrable c R)]
  have h1_nn : 0 ≤ 2 * Real.pi * (1 - Real.cos α) * c := by
    have : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
    positivity
  have h2_nn : 0 ≤ 2 * Real.pi * (R - R ^ 2 / (2 * R)) - 2 * Real.pi * (c - c ^ 2 / (2 * R)) := by
    have halg : 2 * Real.pi * (R - R ^ 2 / (2 * R)) - 2 * Real.pi * (c - c ^ 2 / (2 * R)) =
        Real.pi * (R - c) ^ 2 / R := by
      field_simp [hR.ne']
      ring
    rw [halg]
    positivity
  have hsum : 2 * Real.pi * (1 - Real.cos α) * c +
      (2 * Real.pi * (R - R ^ 2 / (2 * R)) - 2 * Real.pi * (c - c ^ 2 / (2 * R))) =
      Real.pi * R * Real.sin α ^ 2 := by
    dsimp only [c]
    have hsc := Real.sin_sq_add_cos_sq α
    field_simp [hR.ne']
    nlinarith [hsc]
  rw [← hU, lintegral_union measurableSet_Ioc hdisj, hI1, hI2,
    ← ENNReal.ofReal_add h1_nn h2_nn, hsum]

private lemma integral_Z_first_quadrant {R α : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α)
    (hα2 : α ≤ Real.pi / 2) :
    ∫ v in sectorEuc R α, v 2 / ‖v‖ ^ 3 = Real.pi * R * Real.sin α ^ 2 := by
  have hc_nn : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα2⟩
  have hz_int : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3)
      (sectorEuc R α) :=
    (integrableOn_ball_z_helper hR).mono_set (sectorEuc_subset_closedBall R α)
  have hnn : 0 ≤ᵐ[volume.restrict (sectorEuc R α)]
      (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3) := by
    refine (ae_restrict_mem (measurableSet_sectorEuc R α)).mono (fun v hv => ?_)
    have hv2 : 0 ≤ v 2 := (mul_nonneg hc_nn (norm_nonneg v)).trans hv.2
    exact div_nonneg hv2 (pow_nonneg (norm_nonneg v) 3)
  let sectorSlicePos : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ Set.Ioc (0 : ℝ) R ∧ p.2 ∈ disk (rMax R α p.1)}
  have hrMax_meas : Measurable (rMax R α) :=
    Measurable.ite measurableSet_Iic (measurable_id.mul continuous_const.measurable) (by fun_prop)
  have hSlice_meas : MeasurableSet sectorSlicePos :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_le (by fun_prop : Measurable fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2)
        ((hrMax_meas.comp measurable_fst).pow_const 2))
  let g : ℝ × (ℝ × ℝ) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (p.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3)
  have hg_meas : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact measurable_fst.div (by fun_prop)
  have hind_eq : ∀ p : ℝ × (ℝ × ℝ),
      (eucToSlice.symm ⁻¹' sectorEuc R α).indicator g p = sectorSlicePos.indicator g p := by
    rintro ⟨ζ, ξ, η⟩
    rcases eucToSlice_symm_coords ζ ξ η with ⟨h0, h1, h2⟩
    have hnorm : ‖eucToSlice.symm (ζ, (ξ, η))‖ = Real.sqrt (ξ ^ 2 + η ^ 2 + ζ ^ 2) := by
      rw [norm_euc, h0, h1, h2]
    rcases lt_trichotomy ζ 0 with hζ_lt | rfl | hζ_pos
    · have h1not : (ζ, (ξ, η)) ∉ eucToSlice.symm ⁻¹' sectorEuc R α := by
        intro hm
        have hv2 : 0 ≤ eucToSlice.symm (ζ, (ξ, η)) 2 :=
          (mul_nonneg hc_nn (norm_nonneg _)).trans hm.2
        linarith
      have h2not : (ζ, (ξ, η)) ∉ sectorSlicePos := fun hm => hζ_lt.not_ge hm.1.1.le
      rw [Set.indicator_of_notMem h1not, Set.indicator_of_notMem h2not]
    · have hzero : g (0, (ξ, η)) = 0 := by simp [g]
      by_cases hm1 : (0, (ξ, η)) ∈ eucToSlice.symm ⁻¹' sectorEuc R α <;>
        by_cases hm2 : (0, (ξ, η)) ∈ sectorSlicePos <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hm1, hm2, hzero]
    · by_cases hζR : ζ ≤ R
      · have hmem_iff : (ζ, (ξ, η)) ∈ eucToSlice.symm ⁻¹' sectorEuc R α ↔
            (ζ, (ξ, η)) ∈ sectorSlicePos := by
          simp only [Set.mem_preimage, sectorEuc, sectorSlicePos, disk, Set.mem_ofPred_eq,
            Set.mem_Ioc, hζ_pos, hζR, and_self, true_and, h2]
          have hnorm_le : ‖eucToSlice.symm (ζ, (ξ, η))‖ ≤ R ↔ ξ ^ 2 + η ^ 2 + ζ ^ 2 ≤ R ^ 2 := by
            rw [← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sq_euc, h0, h1, h2]
          rw [hnorm_le, hnorm]
          exact rMax_mem_iff hR hα0 hα2 hζ_pos hζR (by positivity)
        by_cases hm : (ζ, (ξ, η)) ∈ sectorSlicePos
        · rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem (fun hm1 => hm (hmem_iff.mp hm1)),
            Set.indicator_of_notMem hm]
      · have h1not : (ζ, (ξ, η)) ∉ eucToSlice.symm ⁻¹' sectorEuc R α := by
          intro hm
          have hle : ζ ^ 2 ≤ R ^ 2 := by
            have := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hm.1
            rw [norm_sq_euc, h0, h1, h2] at this
            nlinarith [sq_nonneg ξ, sq_nonneg η]
          have : ζ ≤ R := (sq_le_sq₀ hζ_pos.le hR.le).mp hle
          exact hζR this
        have h2not : (ζ, (ξ, η)) ∉ sectorSlicePos := fun hm => hζR hm.1.2
        rw [Set.indicator_of_notMem h1not, Set.indicator_of_notMem h2not]
  have hcongr_slice : ∀ p : ℝ × (ℝ × ℝ),
      ENNReal.ofReal (eucToSlice.symm p 2 / ‖eucToSlice.symm p‖ ^ 3) = g p := by
    rintro ⟨ζ, ξ, η⟩
    rcases eucToSlice_symm_coords ζ ξ η with ⟨h0, h1, h2⟩
    dsimp only [g]
    rw [norm_euc, h0, h1, h2]
    ring_nf
  have h_enn : ENNReal.ofReal (∫ v in sectorEuc R α, v 2 / ‖v‖ ^ 3) =
      ENNReal.ofReal (Real.pi * R * Real.sin α ^ 2) := by
    calc
      ENNReal.ofReal (∫ v in sectorEuc R α, v 2 / ‖v‖ ^ 3)
          = ∫⁻ v in sectorEuc R α, ENNReal.ofReal (v 2 / ‖v‖ ^ 3) :=
            ofReal_integral_eq_lintegral_ofReal hz_int hnn
      _ = ∫⁻ p in eucToSlice.symm ⁻¹' sectorEuc R α, g p := by
            rw [← mp_eucToSlice.symm.setLIntegral_comp_preimage_emb
              eucToSlice.symm.measurableEmbedding]
            refine setLIntegral_congr_fun
              ((measurableSet_sectorEuc R α).preimage eucToSlice.symm.measurable)
              (fun p _ => hcongr_slice p)
      _ = ∫⁻ p, (eucToSlice.symm ⁻¹' sectorEuc R α).indicator g p :=
            (lintegral_indicator ((measurableSet_sectorEuc R α).preimage eucToSlice.symm.measurable)
              _).symm
      _ = ∫⁻ p, sectorSlicePos.indicator g p := lintegral_congr hind_eq
      _ = ∫⁻ ζ, ∫⁻ q, sectorSlicePos.indicator g (ζ, q) :=
            lintegral_prod _ (hg_meas.indicator hSlice_meas).aemeasurable
      _ = ∫⁻ ζ in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (diskForceZ R α ζ) := by
            rw [← lintegral_indicator measurableSet_Ioc]
            refine lintegral_congr (fun ζ => ?_)
            by_cases hζ : ζ ∈ Set.Ioc (0 : ℝ) R
            · rw [Set.indicator_of_mem hζ]
              have hcongr_q : (fun q : ℝ × ℝ => sectorSlicePos.indicator g (ζ, q)) =
                  (disk (rMax R α ζ)).indicator (fun q : ℝ × ℝ =>
                    ENNReal.ofReal (ζ / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + ζ ^ 2)) ^ 3)) := by
                ext q
                by_cases hq : q ∈ disk (rMax R α ζ)
                · rw [Set.indicator_of_mem (show (ζ, q) ∈ sectorSlicePos from ⟨hζ, hq⟩),
                    Set.indicator_of_mem hq]
                  dsimp only [g]
                  congr 2
                  ring_nf
                · rw [Set.indicator_of_notMem (fun hm : (ζ, q) ∈ sectorSlicePos => hq hm.2),
                    Set.indicator_of_notMem hq]
              rw [hcongr_q, lintegral_indicator (measurableSet_disk _),
                disk_force_z_rMax hR hα0 hα2 hζ.1 hζ.2]
            · rw [Set.indicator_of_notMem hζ]
              have hzero : (fun q : ℝ × ℝ => sectorSlicePos.indicator g (ζ, q)) = fun _ => 0 := by
                ext q
                exact Set.indicator_of_notMem (fun hm : (ζ, q) ∈ sectorSlicePos => hζ hm.1) _
              rw [hzero, lintegral_zero]
      _ = ENNReal.ofReal (Real.pi * R * Real.sin α ^ 2) :=
            outer_diskForceZ_lintegral hR hα0 hα2
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (measurableSet_sectorEuc R α)
    (fun v hv => div_nonneg ((mul_nonneg hc_nn (norm_nonneg v)).trans hv.2)
      (pow_nonneg (norm_nonneg v) 3))) (by positivity)).mp h_enn

/-! ### Step 4: Extension to `π / 2 < α ≤ π` via Full Ball Minus Complementary Sector -/

private lemma volume_cone_boundary_eq_zero {α : ℝ} (hc : Real.cos α ≠ 0) :
    volume {v : EuclideanSpace ℝ (Fin 3) | v 2 = Real.cos α * ‖v‖} = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 2 = Real.cos α * ‖v‖}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (EuclideanSpace.proj (2 : Fin 3)).continuous
      (continuous_const.mul continuous_norm)).measurableSet
  let T : Set (ℝ × (ℝ × ℝ)) := eucToSlice.symm ⁻¹' S
  have hT_meas : MeasurableSet T := hS_meas.preimage eucToSlice.symm.measurable
  rw [← mp_eucToSlice.symm.measure_preimage hS_meas.nullMeasurableSet]
  change volume T = 0
  rw [← lintegral_indicator_one hT_meas, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_one.indicator hT_meas).aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ (fun ζ => ?_))
  dsimp only
  have hm2 : Measurable (fun q : ℝ × ℝ => T.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (ζ, q)) :=
    (measurable_one.indicator hT_meas).comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ (fun ξ => ?_))
  dsimp only
  let r : ℝ := Real.sqrt ((ζ / Real.cos α) ^ 2 - ζ ^ 2 - ξ ^ 2)
  have hsub : (fun η : ℝ => T.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (ζ, (ξ, η))) ≤
      ({r, -r} : Set ℝ).indicator 1 := by
    intro η
    dsimp only
    by_cases hmem : (ζ, (ξ, η)) ∈ T
    · have hcoords := eucToSlice_symm_coords ζ ξ η
      have heq : ζ = Real.cos α * Real.sqrt (ξ ^ 2 + η ^ 2 + ζ ^ 2) := by
        simpa [T, S, norm_euc, hcoords.1, hcoords.2.1, hcoords.2.2] using hmem
      have hsq : η ^ 2 = (ζ / Real.cos α) ^ 2 - ζ ^ 2 - ξ ^ 2 := by
        have hdiv : ζ / Real.cos α = Real.sqrt (ξ ^ 2 + η ^ 2 + ζ ^ 2) :=
          (div_eq_iff hc).mpr (heq.trans (mul_comm _ _))
        have h1 : (ζ / Real.cos α) ^ 2 = ξ ^ 2 + η ^ 2 + ζ ^ 2 := by
          rw [hdiv, Real.sq_sqrt (by positivity)]
        linarith
      have habs : |η| = r := by
        rw [← Real.sqrt_sq_eq_abs η, hsq]
      have hmem2 : η ∈ ({r, -r} : Set ℝ) := by
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> simp
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
      exact le_rfl
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  refine le_antisymm ((lintegral_mono hsub).trans_eq ?_) zero_le
  have hfin : ({r, -r} : Set ℝ).Finite := (Set.finite_singleton (-r)).insert r
  rw [lintegral_indicator_one hfin.measurableSet]
  exact hfin.measure_zero volume

private lemma integral_Z_eq {R α : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ∫ v in sectorEuc R α, v 2 / ‖v‖ ^ 3 = Real.pi * R * Real.sin α ^ 2 := by
  by_cases hα2 : α ≤ Real.pi / 2
  · exact integral_Z_first_quadrant hR hα0 hα2
  · have hα_gt : Real.pi / 2 < α := not_le.mp hα2
    let α' : ℝ := Real.pi - α
    have hα'0 : 0 ≤ α' := by linarith
    have hα'2 : α' ≤ Real.pi / 2 := by linarith
    let B : Set (EuclideanSpace ℝ (Fin 3)) := flipZ ⁻¹' sectorEuc R α'
    have hB_meas : MeasurableSet B := (measurableSet_sectorEuc R α').preimage flipZ.measurable
    have hunion : sectorEuc R α ∪ B = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
      ext v
      rcases flipZ_coords v with ⟨_, _, h2⟩
      simp only [B, Set.mem_union, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
        sectorEuc, Set.mem_ofPred_eq, flipZ_norm, h2, α', Real.cos_pi_sub]
      constructor
      · rintro (hv | hv) <;> exact hv.1
      · intro hball
        rcases le_total (Real.cos α * ‖v‖) (v 2) with h | h
        · exact Or.inl ⟨hball, h⟩
        · exact Or.inr ⟨hball, by linarith⟩
    have hcos_lt : Real.cos α < 0 := by
      have hanti := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hαπ⟩ hα_gt
      simpa only [Real.cos_pi_div_two] using hanti
    have hinter : sectorEuc R α ∩ B ⊆ {v : EuclideanSpace ℝ (Fin 3) | v 2 = Real.cos α * ‖v‖} := by
      rintro v ⟨hvA, hvB⟩
      rcases flipZ_coords v with ⟨_, _, h2⟩
      simp only [B, Set.mem_preimage, sectorEuc, Set.mem_ofPred_eq, flipZ_norm, h2, α',
        Real.cos_pi_sub] at hvB
      exact le_antisymm (by linarith [hvB.2]) hvA.2
    have hdisj : AEDisjoint volume (sectorEuc R α) B :=
      measure_mono_null hinter (volume_cone_boundary_eq_zero hcos_lt.ne)
    have hball_int : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3)
        (Metric.closedBall 0 R) := integrableOn_ball_z_helper hR
    have hA_int : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3)
        (sectorEuc R α) := hball_int.mono_set (sectorEuc_subset_closedBall R α)
    have hB_sub : B ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
      intro v hv
      exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right, flipZ_norm] using hv.1)
    have hB_int : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3) B :=
      hball_int.mono_set hB_sub
    have hB_val : ∫ v in B, v 2 / ‖v‖ ^ 3 = -(Real.pi * R * Real.sin α ^ 2) := by
      have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3),
          v 2 / ‖v‖ ^ 3 = -(flipZ v 2 / ‖flipZ v‖ ^ 3) := by
        intro v
        rcases flipZ_coords v with ⟨_, _, h2⟩
        rw [h2, flipZ_norm, neg_div, neg_neg]
      calc
        (∫ v in B, v 2 / ‖v‖ ^ 3)
            = ∫ v in B, -(flipZ v 2 / ‖flipZ v‖ ^ 3) := by
              simp_rw [← hcongr]
        _ = - ∫ v in B, flipZ v 2 / ‖flipZ v‖ ^ 3 := integral_neg _
        _ = - ∫ v in sectorEuc R α', v 2 / ‖v‖ ^ 3 := by
              change - ∫ v in flipZ ⁻¹' sectorEuc R α', flipZ v 2 / ‖flipZ v‖ ^ 3 = _
              rw [mp_flipZ.setIntegral_preimage_emb flipZ.measurableEmbedding
                (fun v => v 2 / ‖v‖ ^ 3) (sectorEuc R α')]
        _ = -(Real.pi * R * Real.sin α' ^ 2) := by
              rw [integral_Z_first_quadrant hR hα'0 hα'2]
        _ = -(Real.pi * R * Real.sin α ^ 2) := by
              simp only [α', Real.sin_pi_sub]
    have hsum : (∫ v in sectorEuc R α, v 2 / ‖v‖ ^ 3) + (∫ v in B, v 2 / ‖v‖ ^ 3) = 0 := by
      rw [← setIntegral_union₀ hdisj hB_meas.nullMeasurableSet hA_int hB_int, hunion,
        integral_ball_Z_eq_zero R]
    linarith

end Problem4160

/-! ### Public Theorems (Euclidean Space Form) -/

/-- Integrability of the `X`-component gravitational kernel `v 0 / ‖v‖ ^ 3` on the spherical
sector `{v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2}` for `0 < R` and
`0 ≤ α ≤ π`. -/
public theorem integrableOn_gravitationalForceX_sector_euclidean
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 0 / ‖v‖ ^ 3)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2} := by
  have _ := hα0
  have _ := hαπ
  exact (Problem4160.integrableOn_ball_xy_helper hR 0).mono_set
    (Problem4160.sectorEuc_subset_closedBall R α)

/-- Integrability of the `Y`-component gravitational kernel `v 1 / ‖v‖ ^ 3` on the spherical
sector `{v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2}` for `0 < R` and
`0 ≤ α ≤ π`. -/
public theorem integrableOn_gravitationalForceY_sector_euclidean
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 1 / ‖v‖ ^ 3)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2} := by
  have _ := hα0
  have _ := hαπ
  exact (Problem4160.integrableOn_ball_xy_helper hR 1).mono_set
    (Problem4160.sectorEuc_subset_closedBall R α)

/-- Integrability of the `Z`-component gravitational kernel `v 2 / ‖v‖ ^ 3` on the spherical
sector `{v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2}` for `0 < R` and
`0 ≤ α ≤ π`. -/
public theorem integrableOn_gravitationalForceZ_sector_euclidean
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖v‖ ^ 3)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2} := by
  have _ := hα0
  have _ := hαπ
  exact (Problem4160.integrableOn_ball_z_helper hR).mono_set
    (Problem4160.sectorEuc_subset_closedBall R α)

/-- Demidovich Problem 4160 (`X`-component, Euclidean form):
`G * ρ₀ * ∫ v in V(R, α), v 0 / ‖v‖ ^ 3 = 0`. -/
public theorem gravitationalForceX_sector_euclidean
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (G ρ₀ : ℝ) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2},
          v 0 / ‖v‖ ^ 3 = 0 := by
  have _ := hR
  have _ := hα0
  have _ := hαπ
  change G * ρ₀ * ∫ v in Problem4160.sectorEuc R α, v 0 / ‖v‖ ^ 3 = 0
  rw [Problem4160.integral_X_eq_zero R α, mul_zero]

/-- Demidovich Problem 4160 (`Y`-component, Euclidean form):
`G * ρ₀ * ∫ v in V(R, α), v 1 / ‖v‖ ^ 3 = 0`. -/
public theorem gravitationalForceY_sector_euclidean
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (G ρ₀ : ℝ) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2},
          v 1 / ‖v‖ ^ 3 = 0 := by
  have _ := hR
  have _ := hα0
  have _ := hαπ
  change G * ρ₀ * ∫ v in Problem4160.sectorEuc R α, v 1 / ‖v‖ ^ 3 = 0
  rw [Problem4160.integral_Y_eq_zero R α, mul_zero]

/-- Demidovich Problem 4160 (`Z`-component, Euclidean form):
`G * ρ₀ * ∫ v in V(R, α), v 2 / ‖v‖ ^ 3 = π * G * ρ₀ * R * sin² α`. -/
public theorem gravitationalForceZ_sector_euclidean
    {R α G ρ₀ : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ R ∧ Real.cos α * ‖v‖ ≤ v 2},
          v 2 / ‖v‖ ^ 3 =
      Real.pi * G * ρ₀ * R * Real.sin α ^ 2 := by
  change G * ρ₀ * ∫ v in Problem4160.sectorEuc R α, v 2 / ‖v‖ ^ 3 = _
  rw [Problem4160.integral_Z_eq hR hα0 hαπ]
  ring

/-! ### Cartesian `ℝ × ℝ × ℝ` Form -/

namespace Problem4160

private lemma measurableSet_sectorCart (R α : ℝ) : MeasurableSet (sectorCart R α) :=
  ((isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
    continuous_const).inter
    (isClosed_le (continuous_const.mul
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
        Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))
      (continuous_snd.comp continuous_snd))).measurableSet

private lemma cart_preimage_sector {R : ℝ} (hR : 0 < R) (α : ℝ) :
    cartToEuc ⁻¹' sectorEuc R α = sectorCart R α := by
  ext ⟨ξ, η, ζ⟩
  rcases cartToEuc_coords ξ η ζ with ⟨h0, h1, h2⟩
  have hnorm : ‖cartToEuc (ξ, η, ζ)‖ = Real.sqrt (ξ ^ 2 + η ^ 2 + ζ ^ 2) := by
    rw [norm_euc, h0, h1, h2]
  have hnorm_le : ‖cartToEuc (ξ, η, ζ)‖ ≤ R ↔ ξ ^ 2 + η ^ 2 + ζ ^ 2 ≤ R ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sq_euc, h0, h1, h2]
  simp only [Set.mem_preimage, sectorEuc, sectorCart, Set.mem_ofPred_eq]
  rw [hnorm_le, hnorm, h2]

private lemma cart_norm (p : ℝ × ℝ × ℝ) :
    ‖cartToEuc p‖ = Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
  rcases cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨h0, h1, h2⟩
  rw [norm_euc, h0, h1, h2]

private lemma cart_integrableOn_component {R : ℝ} (hR : 0 < R) (α : ℝ)
    (fe : EuclideanSpace ℝ (Fin 3) → ℝ) (heuc : IntegrableOn fe (sectorEuc R α))
    (fc : ℝ × ℝ × ℝ → ℝ) (hcongr : ∀ p : ℝ × ℝ × ℝ, fe (cartToEuc p) = fc p) :
    IntegrableOn fc (sectorCart R α) := by
  have hcomp := (mp_cartToEuc.integrableOn_comp_preimage cartToEuc.measurableEmbedding
    (f := fe) (s := sectorEuc R α)).mpr heuc
  rw [cart_preimage_sector hR α] at hcomp
  exact hcomp.congr_fun (fun p _ => hcongr p) (measurableSet_sectorCart R α)

private lemma cart_integral_bridge {R : ℝ} (hR : 0 < R) (α : ℝ)
    (fe : EuclideanSpace ℝ (Fin 3) → ℝ) (fc : ℝ × ℝ × ℝ → ℝ)
    (hcongr : ∀ p : ℝ × ℝ × ℝ, fe (cartToEuc p) = fc p) :
    (∫ p in sectorCart R α, fc p) = ∫ v in sectorEuc R α, fe v := by
  rw [← cart_preimage_sector hR α]
  simp_rw [← hcongr]
  exact mp_cartToEuc.setIntegral_preimage_emb cartToEuc.measurableEmbedding fe (sectorEuc R α)

end Problem4160

/-- Integrability of the Cartesian `X`-component kernel
`p.1 / (√(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3` on the spherical sector
`{ξ² + η² + ζ² ≤ R² ∧ cos α · √(ξ² + η² + ζ²) ≤ ζ}` for `0 < R` and `0 ≤ α ≤ π`. -/
public theorem integrableOn_gravitationalForceX_sector
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        p.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
        Real.cos α * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.2} := by
  refine Problem4160.cart_integrableOn_component hR α
    (fun v => v 0 / ‖v‖ ^ 3)
    (integrableOn_gravitationalForceX_sector_euclidean hR hα0 hαπ) _ (fun p => ?_)
  rcases Problem4160.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, _, _⟩
  dsimp only
  rw [hp0, Problem4160.cart_norm]

/-- Integrability of the Cartesian `Y`-component kernel
`p.2.1 / (√(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3` on the spherical sector
`{ξ² + η² + ζ² ≤ R² ∧ cos α · √(ξ² + η² + ζ²) ≤ ζ}` for `0 < R` and `0 ≤ α ≤ π`. -/
public theorem integrableOn_gravitationalForceY_sector
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        p.2.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
        Real.cos α * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.2} := by
  refine Problem4160.cart_integrableOn_component hR α
    (fun v => v 1 / ‖v‖ ^ 3)
    (integrableOn_gravitationalForceY_sector_euclidean hR hα0 hαπ) _ (fun p => ?_)
  rcases Problem4160.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, hp1, _⟩
  dsimp only
  rw [hp1, Problem4160.cart_norm]

/-- Integrability of the Cartesian `Z`-component kernel
`p.2.2 / (√(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3` on the spherical sector
`{ξ² + η² + ζ² ≤ R² ∧ cos α · √(ξ² + η² + ζ²) ≤ ζ}` for `0 < R` and `0 ≤ α ≤ π`. -/
public theorem integrableOn_gravitationalForceZ_sector
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        p.2.2 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
        Real.cos α * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.2} := by
  refine Problem4160.cart_integrableOn_component hR α
    (fun v => v 2 / ‖v‖ ^ 3)
    (integrableOn_gravitationalForceZ_sector_euclidean hR hα0 hαπ) _ (fun p => ?_)
  rcases Problem4160.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, _, hp2⟩
  dsimp only
  rw [hp2, Problem4160.cart_norm]

/-- Demidovich Problem 4160 (Cartesian `X`-component):
`G * ρ₀ * ∭_{V(R, α)} ξ / (√(ξ² + η² + ζ²))³ dξ dη dζ = 0`. -/
public theorem gravitationalForceX_sector
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (G ρ₀ : ℝ) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
            Real.cos α * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.2},
          p.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3 = 0 := by
  change G * ρ₀ * ∫ p in Problem4160.sectorCart R α, _ = 0
  rw [Problem4160.cart_integral_bridge hR α (fun v => v 0 / ‖v‖ ^ 3) _ (fun p => by
    rcases Problem4160.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, _, _⟩
    dsimp only
    rw [hp0, Problem4160.cart_norm])]
  exact gravitationalForceX_sector_euclidean hR hα0 hαπ G ρ₀

/-- Demidovich Problem 4160 (Cartesian `Y`-component):
`G * ρ₀ * ∭_{V(R, α)} η / (√(ξ² + η² + ζ²))³ dξ dη dζ = 0`. -/
public theorem gravitationalForceY_sector
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (G ρ₀ : ℝ) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
            Real.cos α * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.2},
          p.2.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3 = 0 := by
  change G * ρ₀ * ∫ p in Problem4160.sectorCart R α, _ = 0
  rw [Problem4160.cart_integral_bridge hR α (fun v => v 1 / ‖v‖ ^ 3) _ (fun p => by
    rcases Problem4160.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, hp1, _⟩
    dsimp only
    rw [hp1, Problem4160.cart_norm])]
  exact gravitationalForceY_sector_euclidean hR hα0 hαπ G ρ₀

/-- Demidovich Problem 4160 (Cartesian `Z`-component):
`G * ρ₀ * ∭_{V(R, α)} ζ / (√(ξ² + η² + ζ²))³ dξ dη dζ = π * G * ρ₀ * R * sin² α`. -/
public theorem gravitationalForceZ_sector
    {R α G ρ₀ : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
            Real.cos α * Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ p.2.2},
          p.2.2 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 3 =
      Real.pi * G * ρ₀ * R * Real.sin α ^ 2 := by
  change G * ρ₀ * ∫ p in Problem4160.sectorCart R α, _ = _
  rw [Problem4160.cart_integral_bridge hR α (fun v => v 2 / ‖v‖ ^ 3) _ (fun p => by
    rcases Problem4160.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, _, hp2⟩
    dsimp only
    rw [hp2, Problem4160.cart_norm])]
  exact gravitationalForceZ_sector_euclidean hR hα0 hαπ
