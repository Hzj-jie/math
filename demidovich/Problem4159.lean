/-
Problem: Demidovich Problem 4159 (PDF p. 313 / book p. 301, force formulas on PDF p. 312)
Find the Newtonian gravitational attraction force (X, Y, Z) exerted by the homogeneous
right circular cylinder
  V(a, h) : ξ² + η² ≤ a², 0 ≤ ζ ≤ h   (0 < a, 0 ≤ h)
of constant density ρ₀ ∈ ℝ on a unit point mass (m = 1) at an axial point P(0, 0, z) (z ∈ ℝ),
with gravitational constant G ∈ ℝ:
  X = G ρ₀ ∭_{V(a, h)} (ξ / (ξ² + η² + (ζ - z)²)^(3/2)) dξ dη dζ = 0
  Y = G ρ₀ ∭_{V(a, h)} (η / (ξ² + η² + (ζ - z)²)^(3/2)) dξ dη dζ = 0
  Z = G ρ₀ ∭_{V(a, h)} ((ζ - z) / (ξ² + η² + (ζ - z)²)^(3/2)) dξ dη dζ
    = 2 π G ρ₀ (|h - z| - |z| + √(a² + z²) - √(a² + (h - z)²)).
Three explicit region specializations:
  - z ≤ 0:         2 π G ρ₀ (h + √(a² + z²) - √(a² + (h - z)²))
  - 0 ≤ z ≤ h:     2 π G ρ₀ (h - 2 z + √(a² + z²) - √(a² + (h - z)²))
  - h ≤ z:         2 π G ρ₀ (-h + √(a² + z²) - √(a² + (h - z)²)).

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4159 — Gravitational Force of a Homogeneous Cylinder on an Axial Unit Mass

Formalization of the gravitational attraction force `(X, Y, Z)` of a homogeneous right circular
cylinder `V(a, h) : ξ² + η² ≤ a² ∧ 0 ≤ ζ ≤ h` (`0 < a`, `0 ≤ h`) of constant density `ρ₀ : ℝ`
acting on a unit point mass (`m = 1`) at an axial point `P = (0, 0, z)` (`z : ℝ`) via:
1. Cylindrical slicing `((ξ, η), ζ) ∈ disk a ×ˢ Icc 0 h` and 2D polar coordinates in `ℝ≥0∞`
   (`lintegral_comp_polarCoord_symm`), establishing `IntegrableOn` for all three components
   including interior points `0 ≤ z ≤ h`.
2. Measure-preserving coordinate reflections (`ξ ↦ -ξ`, `η ↦ -η`) giving `X = 0` and `Y = 0`.
3. Cylindrical Bochner Fubini (`ζ`-integral first via FTC over `[0, h]`, then radial FTC over
   `[0, a]` for `r / √(r² + c²)` including the singular case `c = 0`), giving the unified `Z`
   formula and its `below`, `inside`, and `above` region specializations.
4. Combined Euclidean (`EuclideanSpace ℝ (Fin 3)`) and Cartesian (`ℝ × ℝ × ℝ`) theorems.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set
open scoped ENNReal

namespace Problem4159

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

private def disk (a : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2}

private lemma measurableSet_disk (a : ℝ) : MeasurableSet (disk a) :=
  (isClosed_le (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
    continuous_const).measurableSet

private def cylEuc (a h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h}

private def cylCart (a h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h}

private def cylDiskZ (a h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  disk a ×ˢ Set.Icc (0 : ℝ) h

private lemma measurableSet_cylDiskZ (a h : ℝ) : MeasurableSet (cylDiskZ a h) :=
  (measurableSet_disk a).prod measurableSet_Icc

private lemma eucToDiskZ_symm_preimage_cyl (a h : ℝ) :
    eucToDiskZ.symm ⁻¹' cylEuc a h = cylDiskZ a h := by
  ext ⟨⟨ξ, η⟩, ζ⟩
  rcases eucToDiskZ_symm_coords ξ η ζ with ⟨h0, h1, h2⟩
  simp only [Set.mem_preimage, cylEuc, cylDiskZ, disk, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq,
    h0, h1, h2]

private lemma measurableSet_cylEuc (a h : ℝ) : MeasurableSet (cylEuc a h) := by
  have heq : cylEuc a h = eucToDiskZ ⁻¹' cylDiskZ a h := by
    rw [← eucToDiskZ_symm_preimage_cyl a h]
    ext v
    simp [Set.mem_preimage]
  rw [heq]
  exact (measurableSet_cylDiskZ a h).preimage eucToDiskZ.measurable

/-! ### Step 1: Absolute Integrability (`IntegrableOn`) for `X`, `Y`, `Z` -/

private lemma integral_inv_r_pow_three_half_linear_le {ϱ : ℝ} (hϱ : 0 < ϱ) (z A B : ℝ)
    (hAB : A ≤ B) :
    (∫⁻ ζ in Set.Icc A B,
        ENNReal.ofReal (ϱ / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3)) ≤
      ENNReal.ofReal (2 / ϱ) := by
  let f : ℝ → ℝ := fun ζ => ϱ / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3
  let G : ℝ → ℝ := fun ζ => (ζ - z) / (ϱ * Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2))
  have hcont : Continuous f := by
    refine continuous_const.div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv : ∀ ζ ∈ Set.uIcc A B, HasDerivAt G (f ζ) ζ := by
    intro ζ _
    have hw_pos : 0 < ϱ ^ 2 + (ζ - z) ^ 2 := by positivity
    have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) := Real.sqrt_pos.mpr hw_pos
    have hs2 : Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) ^ 2 = ϱ ^ 2 + (ζ - z) ^ 2 :=
      Real.sq_sqrt hw_pos.le
    have hu : HasDerivAt (fun t : ℝ => t - z) 1 ζ := (hasDerivAt_id ζ).sub_const z
    have hw : HasDerivAt (fun t : ℝ => ϱ ^ 2 + (t - z) ^ 2) (2 * (ζ - z)) ζ := by
      have hsq : HasDerivAt (fun t : ℝ => (t - z) ^ 2) (2 * (ζ - z)) ζ := by
        convert hu.pow 2 using 1
        ring
      simpa using (hasDerivAt_const ζ (ϱ ^ 2)).fun_add hsq
    have hs : HasDerivAt (fun t : ℝ => Real.sqrt (ϱ ^ 2 + (t - z) ^ 2))
        (2 * (ζ - z) / (2 * Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2))) ζ := hw.sqrt hw_pos.ne'
    have hden : HasDerivAt (fun t : ℝ => ϱ * Real.sqrt (ϱ ^ 2 + (t - z) ^ 2))
        (ϱ * (2 * (ζ - z) / (2 * Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)))) ζ := hs.const_mul ϱ
    have hdiv := hu.div hden (mul_pos hϱ hs_pos).ne'
    refine hdiv.congr_deriv ?_
    dsimp only [f]
    have hpow3 : Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) ^ 3 =
        Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) ^ 2 * Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) := by ring
    rw [hpow3]
    field_simp [hϱ.ne', hs_pos.ne']
    linarith [hs2]
  have hG_bound : ∀ ζ : ℝ, |G ζ| ≤ 1 / ϱ := by
    intro ζ
    have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hle : |ζ - z| ≤ Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs (ζ - z)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ϱ])
    dsimp only [G]
    rw [abs_div, abs_of_pos (mul_pos hϱ hs_pos), div_le_div_iff₀ (mul_pos hϱ hs_pos) hϱ]
    calc
      |ζ - z| * ϱ ≤ Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) * ϱ := by gcongr
      _ = 1 * (ϱ * Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) := by ring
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
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc A B)] f := ae_of_all _ (fun _ => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hf_nn]
  exact ENNReal.ofReal_le_ofReal hle_two

private lemma hasDerivAt_inv_sqrt_quad (ϱ z ζ : ℝ) (hϱ : 0 < ϱ) :
    HasDerivAt (fun t : ℝ => -(1 / Real.sqrt (ϱ ^ 2 + (t - z) ^ 2)))
      ((ζ - z) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3) ζ := by
  have hw_pos : 0 < ϱ ^ 2 + (ζ - z) ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) := Real.sqrt_pos.mpr hw_pos
  have hu : HasDerivAt (fun t : ℝ => t - z) 1 ζ := (hasDerivAt_id ζ).sub_const z
  have hw : HasDerivAt (fun t : ℝ => ϱ ^ 2 + (t - z) ^ 2) (2 * (ζ - z)) ζ := by
    have hsq : HasDerivAt (fun t : ℝ => (t - z) ^ 2) (2 * (ζ - z)) ζ := by
      convert hu.pow 2 using 1
      ring
    simpa using (hasDerivAt_const ζ (ϱ ^ 2)).fun_add hsq
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (ϱ ^ 2 + (t - z) ^ 2))
      (2 * (ζ - z) / (2 * Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2))) ζ := hw.sqrt hw_pos.ne'
  have hinv := (hasDerivAt_const ζ (-1 : ℝ)).fun_div hs hs_pos.ne'
  have hpow3 : Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) ^ 3 =
      Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) ^ 2 * Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2) := by ring
  simpa only [neg_div] using hinv.congr_deriv (by rw [hpow3]; field_simp [hs_pos.ne']; ring)

private lemma integral_abs_sub_inv_r_pow_three_half_le {ϱ s : ℝ} (hϱ : 0 < ϱ) (hs : 0 ≤ s)
    (z : ℝ) :
    (∫⁻ ζ in Set.Icc (-s) s,
        ENNReal.ofReal (|ζ - z| / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3)) ≤
      ENNReal.ofReal (2 / ϱ) := by
  let K : ℝ := s + |z|
  have hK : 0 ≤ K := by positivity
  have hsub : Set.Icc (-s) s ⊆ Set.Icc (z - K) (z + K) := by
    intro ζ hζ
    refine ⟨?_, ?_⟩
    · linarith [hζ.1, le_abs_self z]
    · linarith [hζ.2, neg_le_abs z]
  let f : ℝ → ℝ := fun ζ => |ζ - z| / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3
  have hcont : Continuous f := by
    refine (by fun_prop : Continuous fun ζ : ℝ => |ζ - z|).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  let Fpos : ℝ → ℝ := fun ζ => -(1 / Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2))
  let Fneg : ℝ → ℝ := fun ζ => 1 / Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)
  have hleft_congr : Set.EqOn f (fun ζ => (z - ζ) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3)
      (Set.uIcc (z - K) z) := by
    intro ζ hζ
    rw [Set.uIcc_of_le (by linarith)] at hζ
    dsimp only [f]
    rw [abs_of_nonpos (by linarith [hζ.2])]
    ring
  have hright_congr : Set.EqOn f (fun ζ => (ζ - z) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3)
      (Set.uIcc z (z + K)) := by
    intro ζ hζ
    rw [Set.uIcc_of_le (by linarith)] at hζ
    dsimp only [f]
    rw [abs_of_nonneg (by linarith [hζ.1])]
  have hcont_left : Continuous fun ζ => (z - ζ) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3 := by
    refine (continuous_const.sub continuous_id).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_right : Continuous fun ζ => (ζ - z) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3 := by
    refine (continuous_id.sub continuous_const).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv_left : ∀ ζ ∈ Set.uIcc (z - K) z,
      HasDerivAt Fneg ((z - ζ) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3) ζ := by
    intro ζ _
    have h : HasDerivAt Fneg (-((ζ - z) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3)) ζ := by
      simpa only [neg_neg] using (hasDerivAt_inv_sqrt_quad ϱ z ζ hϱ).fun_neg
    refine h.congr_deriv ?_
    ring
  have hderiv_right : ∀ ζ ∈ Set.uIcc z (z + K),
      HasDerivAt Fpos ((ζ - z) / (Real.sqrt (ϱ ^ 2 + (ζ - z) ^ 2)) ^ 3) ζ :=
    fun ζ _ => hasDerivAt_inv_sqrt_quad ϱ z ζ hϱ
  have hval_left : ∫ ζ in (z - K)..z, f ζ = 1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) := by
    rw [intervalIntegral.integral_congr hleft_congr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_left
        (hcont_left.intervalIntegrable (z - K) z)]
    dsimp only [Fneg]
    simp only [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hϱ.le,
      show z - K - z = -K by ring, neg_sq]
  have hval_right : ∫ ζ in z..(z + K), f ζ = 1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) := by
    rw [intervalIntegral.integral_congr hright_congr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_right
        (hcont_right.intervalIntegrable z (z + K))]
    dsimp only [Fpos]
    simp only [sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hϱ.le,
      show z + K - z = K by ring]
    ring
  have hIcc_le : ∫ ζ in Set.Icc (z - K) (z + K), f ζ ≤ 2 / ϱ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (z - K) z) (hcont.intervalIntegrable z (z + K)),
      hval_left, hval_right]
    have hpos : 0 ≤ 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) := by positivity
    calc
      1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2) + (1 / ϱ - 1 / Real.sqrt (ϱ ^ 2 + K ^ 2))
          ≤ 1 / ϱ + 1 / ϱ := by linarith
      _ = 2 / ϱ := by ring
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (z - K) (z + K))] f :=
    ae_of_all _ (fun _ => by positivity)
  calc
    (∫⁻ ζ in Set.Icc (-s) s, ENNReal.ofReal (f ζ))
        ≤ ∫⁻ ζ in Set.Icc (z - K) (z + K), ENNReal.ofReal (f ζ) :=
          MeasureTheory.lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = ENNReal.ofReal (∫ ζ in Set.Icc (z - K) (z + K), f ζ) :=
          (ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hf_nn).symm
    _ ≤ ENNReal.ofReal (2 / ϱ) := ENNReal.ofReal_le_ofReal hIcc_le

private lemma integrableOn_cyl_of_slice_bound {a h : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_meas : Measurable f)
    (hbound : ∀ ⦃q : ℝ × ℝ⦄, q ∈ disk a → 0 < q.1 ^ 2 + q.2 ^ 2 →
      (∫⁻ ζ in Set.Icc (0 : ℝ) h, ENNReal.ofReal ‖f (eucToDiskZ.symm (q, ζ))‖) ≤
        ENNReal.ofReal (2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) :
    IntegrableOn f (cylEuc a h) := by
  refine ⟨hf_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  let g : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ‖f (eucToDiskZ.symm p)‖
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (hf_meas.comp eucToDiskZ.symm.measurable).norm
  let I : ℝ × ℝ → ℝ≥0∞ := fun q =>
    (disk a).indicator (fun q => ∫⁻ ζ in Set.Icc (0 : ℝ) h, g (q, ζ)) q
  let B_pol : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hB_meas : MeasurableSet B_pol := measurableSet_Ioc.prod measurableSet_Ioo
  have hB_sub : B_pol ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
  have hpre := eucToDiskZ_symm_preimage_cyl a h
  have hS_meas : MeasurableSet (cylDiskZ a h) := measurableSet_cylDiskZ a h
  have hslice : (∫⁻ v in cylEuc a h, ENNReal.ofReal ‖f v‖) = ∫⁻ q : ℝ × ℝ, I q := by
    calc
      (∫⁻ v in cylEuc a h, ENNReal.ofReal ‖f v‖)
          = ∫⁻ p in cylDiskZ a h, g p := by
            rw [← mp_eucToDiskZ.symm.setLIntegral_comp_preimage_emb
              eucToDiskZ.symm.measurableEmbedding _ (cylEuc a h), hpre]
      _ = ∫⁻ p, (cylDiskZ a h).indicator g p := (lintegral_indicator hS_meas _).symm
      _ = ∫⁻ q, ∫⁻ ζ, (cylDiskZ a h).indicator g (q, ζ) :=
            lintegral_prod _ (hg_meas.indicator hS_meas).aemeasurable
      _ = ∫⁻ q : ℝ × ℝ, I q := by
            refine lintegral_congr (fun q => ?_)
            by_cases hq : q ∈ disk a
            · rw [show I q = ∫⁻ ζ in Set.Icc (0 : ℝ) h, g (q, ζ) by
                dsimp only [I]; rw [Set.indicator_of_mem hq]]
              rw [← lintegral_indicator measurableSet_Icc _]
              refine lintegral_congr (fun ζ => ?_)
              by_cases hζ : ζ ∈ Set.Icc (0 : ℝ) h
              · have hp : (q, ζ) ∈ cylDiskZ a h := ⟨hq, hζ⟩
                rw [Set.indicator_of_mem hp, Set.indicator_of_mem hζ]
              · have hp : (q, ζ) ∉ cylDiskZ a h := fun hmem => hζ hmem.2
                rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hζ]
            · rw [show I q = 0 by dsimp only [I]; rw [Set.indicator_of_notMem hq]]
              have hzero : (fun ζ : ℝ => (cylDiskZ a h).indicator g (q, ζ)) = fun _ => 0 := by
                ext ζ
                exact Set.indicator_of_notMem (fun hmem : (q, ζ) ∈ cylDiskZ a h => hq hmem.1) _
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
            have hmem_iff : polarCoord.symm (ϱ, φ) ∈ disk a ↔ (ϱ, φ) ∈ B_pol := by
              simp only [disk, B_pol, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod,
                Set.mem_Ioc, hϱ_pos, true_and, hp.2, and_true, hsq]
              rw [sq_le_sq₀ hϱ_pos.le ha.le]
            by_cases hmem : (ϱ, φ) ∈ B_pol
            · have hmemD : polarCoord.symm (ϱ, φ) ∈ disk a := hmem_iff.mpr hmem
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
                ENNReal.ofReal ϱ * ∫⁻ ζ in Set.Icc (0 : ℝ) h,
                    g (polarCoord.symm (ϱ, φ), ζ)
                    ≤ ENNReal.ofReal ϱ * ENNReal.ofReal (2 / ϱ) := mul_le_mul_right hb _
                _ = ENNReal.ofReal (ϱ * (2 / ϱ)) := (ENNReal.ofReal_mul hϱ_pos.le).symm
                _ = ENNReal.ofReal 2 := by rw [mul_div_cancel₀ 2 hϱ_pos.ne']
            · have hnotD : polarCoord.symm (ϱ, φ) ∉ disk a := fun hm => hmem (hmem_iff.mp hm)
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

private lemma integrableOn_force_xy_helper {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) (k : Fin 2) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc / ‖v - P‖ ^ 3)
      (cylEuc a h) := by
  have hf_meas : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc / ‖v - P‖ ^ 3 := by
    have hcoord : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v k.castSucc :=
      (EuclideanSpace.proj k.castSucc).continuous.measurable
    exact hcoord.div ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 3).measurable
  refine integrableOn_cyl_of_slice_bound ha hf_meas (fun q _ hq_pos => ?_)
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
    (∫⁻ ζ in Set.Icc (0 : ℝ) h,
        ENNReal.ofReal ‖eucToDiskZ.symm (q, ζ) k.castSucc / ‖eucToDiskZ.symm (q, ζ) - P‖ ^ 3‖)
        ≤ ∫⁻ ζ in Set.Icc (0 : ℝ) h,
            ENNReal.ofReal (ϱ / (Real.sqrt (ϱ ^ 2 + (ζ - P 2) ^ 2)) ^ 3) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ (fun ζ _ => ?_))
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_div, norm_pow, norm_norm, dist_eucToDiskZ hP0 hP1 q ζ, hϱ_sq]
          exact div_le_div_of_nonneg_right (hcoord_le ζ) (pow_nonneg (Real.sqrt_nonneg _) 3)
    _ ≤ ENNReal.ofReal (2 / ϱ) :=
          integral_inv_r_pow_three_half_linear_le hϱ (P 2) 0 h hh

private lemma integrableOn_force_z_helper {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      (cylEuc a h) := by
  have hcoord : Measurable fun v : EuclideanSpace ℝ (Fin 3) => v 2 - P 2 :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.sub continuous_const).measurable
  have hf_meas : Measurable fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3 :=
    hcoord.div ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 3).measurable
  refine integrableOn_cyl_of_slice_bound ha hf_meas (fun q _ hq_pos => ?_)
  let ϱ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hϱ : 0 < ϱ := Real.sqrt_pos.mpr hq_pos
  have hϱ_sq : ϱ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq_pos.le
  have hsub : Set.Icc (0 : ℝ) h ⊆ Set.Icc (-h) h := fun _ hζ => ⟨by linarith [hh, hζ.1], hζ.2⟩
  calc
    (∫⁻ ζ in Set.Icc (0 : ℝ) h,
        ENNReal.ofReal ‖(eucToDiskZ.symm (q, ζ) 2 - P 2) / ‖eucToDiskZ.symm (q, ζ) - P‖ ^ 3‖)
        = ∫⁻ ζ in Set.Icc (0 : ℝ) h,
            ENNReal.ofReal (|ζ - P 2| / (Real.sqrt (ϱ ^ 2 + (ζ - P 2) ^ 2)) ^ 3) := by
          refine setLIntegral_congr_fun measurableSet_Icc (fun ζ _ => ?_)
          rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨_, _, h2⟩
          rw [norm_div, norm_pow, norm_norm, h2, Real.norm_eq_abs, dist_eucToDiskZ hP0 hP1 q ζ,
            hϱ_sq]
    _ ≤ ∫⁻ ζ in Set.Icc (-h) h,
            ENNReal.ofReal (|ζ - P 2| / (Real.sqrt (ϱ ^ 2 + (ζ - P 2) ^ 2)) ^ 3) :=
          MeasureTheory.lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ ≤ ENNReal.ofReal (2 / ϱ) :=
          integral_abs_sub_inv_r_pow_three_half_le hϱ hh (P 2)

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

private lemma integral_X_eq_zero (a h : ℝ) {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) :
    ∫ v in cylEuc a h, v 0 / ‖v - P‖ ^ 3 = 0 := by
  have hpre : flipX ⁻¹' cylEuc a h = cylEuc a h := by
    ext v
    rcases flipX_coords v with ⟨h0, h1, h2⟩
    simp only [Set.mem_preimage, cylEuc, Set.mem_ofPred_eq, h0, h1, h2, neg_sq]
  have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3),
      flipX v 0 / ‖flipX v - P‖ ^ 3 = -(v 0 / ‖v - P‖ ^ 3) := by
    intro v
    rcases flipX_coords v with ⟨h0, h1, h2⟩
    have hdist : ‖flipX v - P‖ = ‖v - P‖ := by
      rw [norm_sub_euc, norm_sub_euc, h0, h1, h2, hP0, sub_zero, sub_zero, neg_sq]
    rw [h0, hdist, neg_div]
  have heq : ∫ v in cylEuc a h, v 0 / ‖v - P‖ ^ 3 =
      - ∫ v in cylEuc a h, v 0 / ‖v - P‖ ^ 3 := by
    calc
      ∫ v in cylEuc a h, v 0 / ‖v - P‖ ^ 3
          = ∫ v in flipX ⁻¹' cylEuc a h, flipX v 0 / ‖flipX v - P‖ ^ 3 :=
            (mp_flipX.setIntegral_preimage_emb flipX.measurableEmbedding
              (fun v => v 0 / ‖v - P‖ ^ 3) (cylEuc a h)).symm
      _ = ∫ v in cylEuc a h, -(v 0 / ‖v - P‖ ^ 3) := by
            rw [hpre]
            simp_rw [hcongr]
      _ = - ∫ v in cylEuc a h, v 0 / ‖v - P‖ ^ 3 := integral_neg _
  linarith

private lemma integral_Y_eq_zero (a h : ℝ) {P : EuclideanSpace ℝ (Fin 3)} (hP1 : P 1 = 0) :
    ∫ v in cylEuc a h, v 1 / ‖v - P‖ ^ 3 = 0 := by
  have hpre : flipY ⁻¹' cylEuc a h = cylEuc a h := by
    ext v
    rcases flipY_coords v with ⟨h0, h1, h2⟩
    simp only [Set.mem_preimage, cylEuc, Set.mem_ofPred_eq, h0, h1, h2, neg_sq]
  have hcongr : ∀ v : EuclideanSpace ℝ (Fin 3),
      flipY v 1 / ‖flipY v - P‖ ^ 3 = -(v 1 / ‖v - P‖ ^ 3) := by
    intro v
    rcases flipY_coords v with ⟨h0, h1, h2⟩
    have hdist : ‖flipY v - P‖ = ‖v - P‖ := by
      rw [norm_sub_euc, norm_sub_euc, h0, h1, h2, hP1, sub_zero, sub_zero, neg_sq]
    rw [h1, hdist, neg_div]
  have heq : ∫ v in cylEuc a h, v 1 / ‖v - P‖ ^ 3 =
      - ∫ v in cylEuc a h, v 1 / ‖v - P‖ ^ 3 := by
    calc
      ∫ v in cylEuc a h, v 1 / ‖v - P‖ ^ 3
          = ∫ v in flipY ⁻¹' cylEuc a h, flipY v 1 / ‖flipY v - P‖ ^ 3 :=
            (mp_flipY.setIntegral_preimage_emb flipY.measurableEmbedding
              (fun v => v 1 / ‖v - P‖ ^ 3) (cylEuc a h)).symm
      _ = ∫ v in cylEuc a h, -(v 1 / ‖v - P‖ ^ 3) := by
            rw [hpre]
            simp_rw [hcongr]
      _ = - ∫ v in cylEuc a h, v 1 / ‖v - P‖ ^ 3 := integral_neg _
  linarith

/-! ### Step 3: `Z`-Component via Cylindrical Fubini (`ζ` First, Then `ϱ`) -/

private noncomputable def innerZ (z h ϱ : ℝ) : ℝ :=
  1 / Real.sqrt (ϱ ^ 2 + z ^ 2) - 1 / Real.sqrt (ϱ ^ 2 + (h - z) ^ 2)

private lemma integral_inner_zeta_eq {h : ℝ} (hh : 0 ≤ h) {q : ℝ × ℝ}
    (hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2) (z : ℝ) :
    ∫ ζ in Set.Icc (0 : ℝ) h,
        (ζ - z) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - z) ^ 2)) ^ 3 =
      innerZ z h (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) := by
  let ϱ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  have hϱ : 0 < ϱ := Real.sqrt_pos.mpr hq_pos
  have hϱ_sq : ϱ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq_pos.le
  let f : ℝ → ℝ := fun ζ => (ζ - z) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - z) ^ 2)) ^ 3
  have hcont : Continuous f := by
    refine (continuous_id.sub continuous_const).div ?_ (fun ζ => ?_)
    · exact ((by fun_prop : Continuous fun ζ : ℝ =>
        Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - z) ^ 2)).pow 3)
    · exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hderiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun t : ℝ => -(1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (t - z) ^ 2))) (f ζ) ζ := by
    intro ζ _
    simpa only [hϱ_sq] using hasDerivAt_inv_sqrt_quad ϱ z ζ hϱ
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 h)]
  dsimp only [innerZ]
  rw [hϱ_sq, zero_sub, neg_sq]
  ring

private lemma integral_cyl_eq_disk_zeta {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    ∫ v in cylEuc a h, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      ∫ q in disk a,
        ∫ ζ in Set.Icc (0 : ℝ) h,
          (ζ - P 2) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - P 2) ^ 2)) ^ 3 := by
  have hz_int : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      (cylEuc a h) := integrableOn_force_z_helper ha hh hP0 hP1
  let g : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => (p.2 - P 2) / (Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + (p.2 - P 2) ^ 2)) ^ 3
  have hg_on : IntegrableOn g (cylDiskZ a h) := by
    have hcomp := (mp_eucToDiskZ.symm.integrableOn_comp_preimage
      eucToDiskZ.symm.measurableEmbedding
      (f := fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      (s := cylEuc a h)).mpr hz_int
    rw [eucToDiskZ_symm_preimage_cyl a h] at hcomp
    refine hcomp.congr_fun ?_ (measurableSet_cylDiskZ a h)
    rintro ⟨q, ζ⟩ _
    rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨_, _, h2⟩
    simp only [Function.comp_apply, g, h2, dist_eucToDiskZ hP0 hP1 q ζ]
  have hg_ind : Integrable ((cylDiskZ a h).indicator g) :=
    (integrable_indicator_iff (measurableSet_cylDiskZ a h)).mpr hg_on
  have hcongr_cyl : ∀ p : (ℝ × ℝ) × ℝ,
      (eucToDiskZ.symm p 2 - P 2) / ‖eucToDiskZ.symm p - P‖ ^ 3 = g p := by
    rintro ⟨q, ζ⟩
    rcases eucToDiskZ_symm_coords q.1 q.2 ζ with ⟨_, _, h2⟩
    dsimp only [g]
    rw [h2, dist_eucToDiskZ hP0 hP1 q ζ]
  calc
    ∫ v in cylEuc a h, (v 2 - P 2) / ‖v - P‖ ^ 3
        = ∫ p in cylDiskZ a h, g p := by
          rw [← eucToDiskZ_symm_preimage_cyl a h]
          simp_rw [← hcongr_cyl]
          exact mp_eucToDiskZ.symm.setIntegral_preimage_emb eucToDiskZ.symm.measurableEmbedding
            (fun v => (v 2 - P 2) / ‖v - P‖ ^ 3) (cylEuc a h) |>.symm
    _ = ∫ p, (cylDiskZ a h).indicator g p :=
          (integral_indicator (measurableSet_cylDiskZ a h)).symm
    _ = ∫ q : ℝ × ℝ, ∫ ζ : ℝ, (cylDiskZ a h).indicator g (q, ζ) :=
          integral_prod ((cylDiskZ a h).indicator g) hg_ind
    _ = ∫ q : ℝ × ℝ, (disk a).indicator (fun q => ∫ ζ in Set.Icc (0 : ℝ) h, g (q, ζ)) q := by
          refine integral_congr_ae (ae_of_all _ (fun q => ?_))
          by_cases hq : q ∈ disk a
          · rw [Set.indicator_of_mem hq, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (ae_of_all _ (fun ζ => ?_))
            dsimp only
            by_cases hζ : ζ ∈ Set.Icc (0 : ℝ) h
            · rw [Set.indicator_of_mem (show (q, ζ) ∈ cylDiskZ a h from ⟨hq, hζ⟩),
                Set.indicator_of_mem hζ]
            · rw [Set.indicator_of_notMem (fun hmem : (q, ζ) ∈ cylDiskZ a h => hζ hmem.2),
                Set.indicator_of_notMem hζ]
          · rw [Set.indicator_of_notMem hq]
            have hzero : (fun ζ : ℝ => (cylDiskZ a h).indicator g (q, ζ)) = fun _ => 0 := by
              ext ζ
              exact Set.indicator_of_notMem (fun hmem : (q, ζ) ∈ cylDiskZ a h => hq hmem.1) _
            dsimp only
            rw [hzero, integral_zero]
    _ = ∫ q in disk a, ∫ ζ in Set.Icc (0 : ℝ) h, g (q, ζ) :=
          integral_indicator (measurableSet_disk a)

private lemma rho_div_sqrt_add_sq_bound {ϱ : ℝ} (hϱ : 0 < ϱ) (c : ℝ) :
    0 ≤ ϱ / Real.sqrt (ϱ ^ 2 + c ^ 2) ∧ ϱ / Real.sqrt (ϱ ^ 2 + c ^ 2) ≤ 1 := by
  have hrt : ϱ ≤ Real.sqrt (ϱ ^ 2 + c ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hϱ.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg c))
  exact ⟨by positivity, (div_le_one (hϱ.trans_le hrt)).mpr hrt⟩

private lemma integral_disk_eq_rho_interval {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    (∫ q in disk a,
        ∫ ζ in Set.Icc (0 : ℝ) h,
          (ζ - z) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - z) ^ 2)) ^ 3) =
      (2 * Real.pi) * ∫ ϱ in (0 : ℝ)..a, ϱ * innerZ z h ϱ := by
  let Fq : ℝ × ℝ → ℝ := fun q =>
    ∫ ζ in Set.Icc (0 : ℝ) h, (ζ - z) / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - z) ^ 2)) ^ 3
  let B_pol : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi
  let H_pol : ℝ × ℝ → ℝ := fun p => p.1 * innerZ z h p.1
  have hB_meas : MeasurableSet B_pol := measurableSet_Ioc.prod measurableSet_Ioo
  have hB_sub : B_pol ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
  have hH_meas : Measurable H_pol := by
    have hr1 : Measurable fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + z ^ 2) := by fun_prop
    have hr2 : Measurable fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + (h - z) ^ 2) := by fun_prop
    exact measurable_fst.mul ((measurable_const.div hr1).sub (measurable_const.div hr2))
  have hH_int : IntegrableOn H_pol B_pol := by
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => (2 : ℝ)) B_pol := by
      refine integrableOn_const ?_
      dsimp only [B_pol]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    refine hconst.mono' hH_meas.aestronglyMeasurable ?_
    refine (ae_restrict_mem hB_meas).mono (fun ⟨ϱ, φ⟩ hp => ?_)
    have hb1 := rho_div_sqrt_add_sq_bound hp.1.1 z
    have hb2 := rho_div_sqrt_add_sq_bound hp.1.1 (h - z)
    dsimp only [H_pol, innerZ]
    rw [mul_sub, mul_one_div, mul_one_div, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  have hcongr_pol : ∀ p ∈ polarCoord.target,
      p.1 • ((disk a).indicator Fq) (polarCoord.symm p) = B_pol.indicator H_pol p := by
    rintro ⟨ϱ, φ⟩ hp
    rw [polarCoord_target, Set.mem_prod] at hp
    have hϱ_pos : 0 < ϱ := hp.1
    have hsq : (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 = ϱ ^ 2 := by
      calc
        (ϱ * Real.cos φ) ^ 2 + (ϱ * Real.sin φ) ^ 2 =
            ϱ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = ϱ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem_iff : polarCoord.symm (ϱ, φ) ∈ disk a ↔ (ϱ, φ) ∈ B_pol := by
      simp only [disk, B_pol, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod,
        Set.mem_Ioc, hϱ_pos, true_and, hp.2, and_true, hsq]
      rw [sq_le_sq₀ hϱ_pos.le ha.le]
    by_cases hmem : (ϱ, φ) ∈ B_pol
    · have hmemD : polarCoord.symm (ϱ, φ) ∈ disk a := hmem_iff.mpr hmem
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
      rw [integral_inner_zeta_eq hh hq_pos z, hrt]
    · have hnotD : polarCoord.symm (ϱ, φ) ∉ disk a := fun hm => hmem (hmem_iff.mp hm)
      rw [Set.indicator_of_notMem hnotD, Set.indicator_of_notMem hmem, smul_zero]
  calc
    (∫ q in disk a, Fq q)
        = ∫ q, (disk a).indicator Fq q := (integral_indicator (measurableSet_disk a)).symm
    _ = ∫ p in polarCoord.target, p.1 • ((disk a).indicator Fq) (polarCoord.symm p) :=
          (integral_comp_polarCoord_symm ((disk a).indicator Fq)).symm
    _ = ∫ p in polarCoord.target, B_pol.indicator H_pol p :=
          setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr_pol
    _ = ∫ p in polarCoord.target ∩ B_pol, H_pol p := setIntegral_indicator hB_meas
    _ = ∫ p in B_pol, H_pol p := by rw [Set.inter_eq_right.mpr hB_sub]
    _ = ∫ ϱ in Set.Ioc (0 : ℝ) a, ∫ _φ in Set.Ioo (-Real.pi) Real.pi, ϱ * innerZ z h ϱ :=
          setIntegral_prod H_pol hH_int
    _ = ∫ ϱ in Set.Ioc (0 : ℝ) a, (2 * Real.pi) * (ϱ * innerZ z h ϱ) := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun ϱ _ => ?_)
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
            sub_neg_eq_add, ← two_mul, smul_eq_mul]
    _ = (2 * Real.pi) * ∫ ϱ in (0 : ℝ)..a, ϱ * innerZ z h ϱ := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le]

private lemma intervalIntegrable_rho_div_sqrt {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntervalIntegrable (fun ϱ : ℝ => ϱ / Real.sqrt (ϱ ^ 2 + c ^ 2)) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
  have hmeas : Measurable fun ϱ : ℝ => ϱ / Real.sqrt (ϱ ^ 2 + c ^ 2) :=
    measurable_id.div (by fun_prop)
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 a) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hconst.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono (fun ϱ hϱ => ?_)
  have hb := rho_div_sqrt_add_sq_bound hϱ.1 c
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private lemma integral_rho_div_sqrt_eq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ ϱ in (0 : ℝ)..a, ϱ / Real.sqrt (ϱ ^ 2 + c ^ 2) = Real.sqrt (a ^ 2 + c ^ 2) - |c| := by
  have hcont : ContinuousOn (fun ϱ : ℝ => Real.sqrt (ϱ ^ 2 + c ^ 2)) (Set.Icc 0 a) := by fun_prop
  have hderiv : ∀ ϱ ∈ Set.Ioo 0 a,
      HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + c ^ 2)) (ϱ / Real.sqrt (ϱ ^ 2 + c ^ 2)) ϱ := by
    intro ϱ hϱ
    have hϱ_pos : 0 < ϱ := hϱ.1
    have hw_pos : 0 < ϱ ^ 2 + c ^ 2 := by positivity
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2 + c ^ 2) (2 * ϱ) ϱ := by
      simpa using (hasDerivAt_pow 2 ϱ).add_const (c ^ 2)
    refine (hsq.sqrt hw_pos.ne').congr_deriv ?_
    have hs_pos : 0 < Real.sqrt (ϱ ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hw_pos
    field_simp [hs_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont hderiv
    (intervalIntegrable_rho_div_sqrt ha c)]
  simp [Real.sqrt_sq_eq_abs]

private lemma integral_Z_eq_unified {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    ∫ v in cylEuc a h, (v 2 - P 2) / ‖v - P‖ ^ 3 =
      2 * Real.pi *
        (|h - P 2| - |P 2| + Real.sqrt (a ^ 2 + P 2 ^ 2) -
          Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) := by
  have hcongr : Set.EqOn (fun ϱ : ℝ => ϱ * innerZ (P 2) h ϱ)
      (fun ϱ : ℝ => ϱ / Real.sqrt (ϱ ^ 2 + P 2 ^ 2) - ϱ / Real.sqrt (ϱ ^ 2 + (h - P 2) ^ 2))
      (Set.uIcc 0 a) := by
    intro ϱ _
    dsimp only [innerZ]
    ring
  rw [integral_cyl_eq_disk_zeta ha hh hP0 hP1, integral_disk_eq_rho_interval ha hh (P 2),
    intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (intervalIntegrable_rho_div_sqrt ha (P 2))
      (intervalIntegrable_rho_div_sqrt ha (h - P 2)),
    integral_rho_div_sqrt_eq ha (P 2), integral_rho_div_sqrt_eq ha (h - P 2)]
  ring

private lemma abs_diff_below {h z : ℝ} (hz : z ≤ 0) (hh : 0 ≤ h) :
    |h - z| - |z| = h := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos hz]
  ring

private lemma abs_diff_inside {h z : ℝ} (hz0 : 0 ≤ z) (hzh : z ≤ h) :
    |h - z| - |z| = h - 2 * z := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg hz0]
  ring

private lemma abs_diff_above {h z : ℝ} (hz : h ≤ z) (hh : 0 ≤ h) :
    |h - z| - |z| = -h := by
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

end Problem4159

/-! ### Public Theorems (Euclidean Space Form) -/

/-- Integrability of the `X`-component gravitational kernel `v 0 / ‖v - P‖ ^ 3` on the cylinder
`{v | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h}` for `0 < a`, `0 ≤ h`, and axial point
`P(0, 0, z)` (`P 0 = 0`, `P 1 = 0`), including `0 ≤ P 2 ≤ h`. -/
public theorem integrableOn_gravitationalForceX_cylinder_euclidean
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 0 / ‖v - P‖ ^ 3)
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h} :=
  Problem4159.integrableOn_force_xy_helper ha hh hP0 hP1 0

/-- Integrability of the `Y`-component gravitational kernel `v 1 / ‖v - P‖ ^ 3` on the cylinder
`{v | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h}` for `0 < a`, `0 ≤ h`, and axial point
`P(0, 0, z)` (`P 0 = 0`, `P 1 = 0`), including `0 ≤ P 2 ≤ h`. -/
public theorem integrableOn_gravitationalForceY_cylinder_euclidean
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => v 1 / ‖v - P‖ ^ 3)
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h} :=
  Problem4159.integrableOn_force_xy_helper ha hh hP0 hP1 1

/-- Integrability of the `Z`-component gravitational kernel `(v 2 - P 2) / ‖v - P‖ ^ 3` on the
cylinder `{v | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h}` for `0 < a`, `0 ≤ h`, and axial
point `P(0, 0, z)` (`P 0 = 0`, `P 1 = 0`), including `0 ≤ P 2 ≤ h`. -/
public theorem integrableOn_gravitationalForceZ_cylinder_euclidean
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => (v 2 - P 2) / ‖v - P‖ ^ 3)
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h} :=
  Problem4159.integrableOn_force_z_helper ha hh hP0 hP1

/-- Demidovich Problem 4159 (`X`-component, Euclidean form):
`G * ρ₀ * ∫ v in V(a, h), v 0 / ‖v - P‖ ^ 3 = 0`. -/
public theorem gravitationalForceX_cylinder_euclidean
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (G ρ₀ : ℝ) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
          v 0 / ‖v - P‖ ^ 3 = 0 := by
  have _ := ha
  have _ := hh
  have _ := hP1
  change G * ρ₀ * ∫ v in Problem4159.cylEuc a h, _ = 0
  rw [Problem4159.integral_X_eq_zero a h hP0, mul_zero]

/-- Demidovich Problem 4159 (`Y`-component, Euclidean form):
`G * ρ₀ * ∫ v in V(a, h), v 1 / ‖v - P‖ ^ 3 = 0`. -/
public theorem gravitationalForceY_cylinder_euclidean
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (G ρ₀ : ℝ) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
          v 1 / ‖v - P‖ ^ 3 = 0 := by
  have _ := ha
  have _ := hh
  have _ := hP0
  change G * ρ₀ * ∫ v in Problem4159.cylEuc a h, _ = 0
  rw [Problem4159.integral_Y_eq_zero a h hP1, mul_zero]

/-- Demidovich Problem 4159 (`Z`-component, unified Euclidean form for all `P 2 : ℝ`):
`G * ρ₀ * ∫ v in V(a, h), (v 2 - P 2) / ‖v - P‖ ^ 3 =`
`2 * π * G * ρ₀ * (|h - P 2| - |P 2| + √(a² + P 2²) - √(a² + (h - P 2)²))`. -/
public theorem gravitationalForceZ_cylinder_euclidean
    {a h G ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
          (v 2 - P 2) / ‖v - P‖ ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (|h - P 2| - |P 2| + Real.sqrt (a ^ 2 + P 2 ^ 2) -
          Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) := by
  change G * ρ₀ * ∫ v in Problem4159.cylEuc a h, _ = _
  rw [Problem4159.integral_Z_eq_unified ha hh hP0 hP1]
  ring

/-- Demidovich Problem 4159 (`Z`-component, Euclidean form below the cylinder, `P 2 ≤ 0`):
`2 * π * G * ρ₀ * (h + √(a² + P 2²) - √(a² + (h - P 2)²))`. -/
public theorem gravitationalForceZ_cylinder_below_euclidean
    {a h G ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hz : P 2 ≤ 0) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
          (v 2 - P 2) / ‖v - P‖ ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (h + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) := by
  rw [gravitationalForceZ_cylinder_euclidean ha hh hP0 hP1,
    show |h - P 2| - |P 2| + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2) =
      h + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2) by
      linarith [Problem4159.abs_diff_below hz hh]]

/-- Demidovich Problem 4159 (`Z`-component, Euclidean form inside or on the cylinder faces,
`0 ≤ P 2 ≤ h`): `2 * π * G * ρ₀ * (h - 2 * P 2 + √(a² + P 2²) - √(a² + (h - P 2)²))`. -/
public theorem gravitationalForceZ_cylinder_inside_euclidean
    {a h G ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hz0 : 0 ≤ P 2) (hzh : P 2 ≤ h) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
          (v 2 - P 2) / ‖v - P‖ ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (h - 2 * P 2 + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) := by
  rw [gravitationalForceZ_cylinder_euclidean ha hh hP0 hP1,
    show |h - P 2| - |P 2| + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2) =
      h - 2 * P 2 + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2) by
      linarith [Problem4159.abs_diff_inside hz0 hzh]]

/-- Demidovich Problem 4159 (`Z`-component, Euclidean form above the cylinder, `h ≤ P 2`):
`2 * π * G * ρ₀ * (-h + √(a² + P 2²) - √(a² + (h - P 2)²))`. -/
public theorem gravitationalForceZ_cylinder_above_euclidean
    {a h G ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hz : h ≤ P 2) :
    G * ρ₀ *
        ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
          (v 2 - P 2) / ‖v - P‖ ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (-h + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) := by
  rw [gravitationalForceZ_cylinder_euclidean ha hh hP0 hP1,
    show |h - P 2| - |P 2| + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2) =
      -h + Real.sqrt (a ^ 2 + P 2 ^ 2) - Real.sqrt (a ^ 2 + (h - P 2) ^ 2) by
      linarith [Problem4159.abs_diff_above hz hh]]

/-! ### Cartesian `ℝ × ℝ × ℝ` Form -/

namespace Problem4159

private lemma measurableSet_cylCart (a h : ℝ) : MeasurableSet (cylCart a h) :=
  (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2)
    continuous_const).measurableSet.inter
    ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).measurableSet.inter
      (isClosed_le (continuous_snd.comp continuous_snd) continuous_const).measurableSet)

private lemma cart_preimage_cyl (a h : ℝ) :
    cartToEuc ⁻¹' cylEuc a h = cylCart a h := by
  ext ⟨ξ, η, ζ⟩
  rcases cartToEuc_coords ξ η ζ with ⟨h0, h1, h2⟩
  simp only [Set.mem_preimage, cylEuc, cylCart, Set.mem_ofPred_eq, h0, h1, h2]

private lemma cart_dist_axial (z : ℝ) (p : ℝ × ℝ × ℝ) :
    ‖cartToEuc p - cartToEuc (0, 0, z)‖ =
      Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2) := by
  rcases cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, hp1, hp2⟩
  rcases cartToEuc_coords 0 0 z with ⟨hz0, hz1, hz2⟩
  rw [norm_sub_euc, hp0, hp1, hp2, hz0, hz1, hz2, sub_zero, sub_zero]

private lemma cart_integrableOn_component {a h : ℝ}
    (fe : EuclideanSpace ℝ (Fin 3) → ℝ) (heuc : IntegrableOn fe (cylEuc a h))
    (fc : ℝ × ℝ × ℝ → ℝ) (hcongr : ∀ p : ℝ × ℝ × ℝ, fe (cartToEuc p) = fc p) :
    IntegrableOn fc (cylCart a h) := by
  have hcomp := (mp_cartToEuc.integrableOn_comp_preimage cartToEuc.measurableEmbedding
    (f := fe) (s := cylEuc a h)).mpr heuc
  rw [cart_preimage_cyl a h] at hcomp
  exact hcomp.congr_fun (fun p _ => hcongr p) (measurableSet_cylCart a h)

private lemma cart_integral_bridge (a h : ℝ)
    (fe : EuclideanSpace ℝ (Fin 3) → ℝ) (fc : ℝ × ℝ × ℝ → ℝ)
    (hcongr : ∀ p : ℝ × ℝ × ℝ, fe (cartToEuc p) = fc p) :
    (∫ p in cylCart a h, fc p) = ∫ v in cylEuc a h, fe v := by
  rw [← cart_preimage_cyl a h]
  simp_rw [← hcongr]
  exact mp_cartToEuc.setIntegral_preimage_emb cartToEuc.measurableEmbedding fe (cylEuc a h)

private lemma cart_Z_integral_eq (a h z : ℝ) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
        (p.2.2 - z) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3) =
      ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
        (v 2 - cartToEuc (0, 0, z) 2) / ‖v - cartToEuc (0, 0, z)‖ ^ 3 := by
  rcases cartToEuc_coords 0 0 z with ⟨_, _, hz2⟩
  exact cart_integral_bridge a h _ _ (fun p => by
    rcases cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, _, hp2⟩
    dsimp only
    rw [hp2, hz2, cart_dist_axial])

end Problem4159

/-- Integrability of the Cartesian `X`-component kernel
`p.1 / (√(p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3` on
`{ξ² + η² ≤ a² ∧ 0 ≤ ζ ≤ h}` for `0 < a`, `0 ≤ h`, and axial coordinate `z : ℝ`. -/
public theorem integrableOn_gravitationalForceX_cylinder
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        p.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h} := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, _⟩
  refine Problem4159.cart_integrableOn_component
    (fun v => v 0 / ‖v - Problem4159.cartToEuc (0, 0, z)‖ ^ 3)
    (integrableOn_gravitationalForceX_cylinder_euclidean ha hh hP0 hP1) _ (fun p => ?_)
  rcases Problem4159.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, _, _⟩
  dsimp only
  rw [hp0, Problem4159.cart_dist_axial]

/-- Integrability of the Cartesian `Y`-component kernel
`p.2.1 / (√(p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3` on
`{ξ² + η² ≤ a² ∧ 0 ≤ ζ ≤ h}` for `0 < a`, `0 ≤ h`, and axial coordinate `z : ℝ`. -/
public theorem integrableOn_gravitationalForceY_cylinder
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        p.2.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h} := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, _⟩
  refine Problem4159.cart_integrableOn_component
    (fun v => v 1 / ‖v - Problem4159.cartToEuc (0, 0, z)‖ ^ 3)
    (integrableOn_gravitationalForceY_cylinder_euclidean ha hh hP0 hP1) _ (fun p => ?_)
  rcases Problem4159.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, hp1, _⟩
  dsimp only
  rw [hp1, Problem4159.cart_dist_axial]

/-- Integrability of the Cartesian `Z`-component kernel
`(p.2.2 - z) / (√(p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3` on
`{ξ² + η² ≤ a² ∧ 0 ≤ ζ ≤ h}` for `0 < a`, `0 ≤ h`, and axial coordinate `z : ℝ`. -/
public theorem integrableOn_gravitationalForceZ_cylinder
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        (p.2.2 - z) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3)
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h} := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, _⟩
  refine Problem4159.cart_integrableOn_component
    (fun v => (v 2 - Problem4159.cartToEuc (0, 0, z) 2) /
      ‖v - Problem4159.cartToEuc (0, 0, z)‖ ^ 3)
    (integrableOn_gravitationalForceZ_cylinder_euclidean ha hh hP0 hP1) _ (fun p => ?_)
  rcases Problem4159.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, _, hp2⟩
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨_, _, hz2⟩
  dsimp only
  rw [hp2, hz2, Problem4159.cart_dist_axial]

/-- Demidovich Problem 4159 (Cartesian `X`-component):
`G * ρ₀ * ∭_{ξ² + η² ≤ a², 0 ≤ ζ ≤ h} ξ / (√(ξ² + η² + (ζ - z)²))³ dξ dη dζ = 0`. -/
public theorem gravitationalForceX_cylinder
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (G ρ₀ z : ℝ) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
          p.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3 = 0 := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, _⟩
  change G * ρ₀ * ∫ p in Problem4159.cylCart a h, _ = 0
  rw [Problem4159.cart_integral_bridge a h
    (fun v => v 0 / ‖v - Problem4159.cartToEuc (0, 0, z)‖ ^ 3) _ (fun p => by
      rcases Problem4159.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, _, _⟩
      dsimp only
      rw [hp0, Problem4159.cart_dist_axial])]
  exact gravitationalForceX_cylinder_euclidean ha hh G ρ₀ hP0 hP1

/-- Demidovich Problem 4159 (Cartesian `Y`-component):
`G * ρ₀ * ∭_{ξ² + η² ≤ a², 0 ≤ ζ ≤ h} η / (√(ξ² + η² + (ζ - z)²))³ dξ dη dζ = 0`. -/
public theorem gravitationalForceY_cylinder
    {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (G ρ₀ z : ℝ) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
          p.2.1 / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3 = 0 := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, _⟩
  change G * ρ₀ * ∫ p in Problem4159.cylCart a h, _ = 0
  rw [Problem4159.cart_integral_bridge a h
    (fun v => v 1 / ‖v - Problem4159.cartToEuc (0, 0, z)‖ ^ 3) _ (fun p => by
      rcases Problem4159.cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨_, hp1, _⟩
      dsimp only
      rw [hp1, Problem4159.cart_dist_axial])]
  exact gravitationalForceY_cylinder_euclidean ha hh G ρ₀ hP0 hP1

/-- Demidovich Problem 4159 (Cartesian `Z`-component, unified form for all `z : ℝ`):
`G * ρ₀ * ∭_{ξ² + η² ≤ a², 0 ≤ ζ ≤ h} (ζ - z) / (√(ξ² + η² + (ζ - z)²))³ dξ dη dζ =`
`2 * π * G * ρ₀ * (|h - z| - |z| + √(a² + z²) - √(a² + (h - z)²))`. -/
public theorem gravitationalForceZ_cylinder
    {a h G ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
          (p.2.2 - z) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (|h - z| - |z| + Real.sqrt (a ^ 2 + z ^ 2) - Real.sqrt (a ^ 2 + (h - z) ^ 2)) := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, hP2⟩
  rw [Problem4159.cart_Z_integral_eq a h z,
    gravitationalForceZ_cylinder_euclidean ha hh hP0 hP1, hP2]

/-- Demidovich Problem 4159 (Cartesian `Z`-component below the cylinder, `z ≤ 0`):
`2 * π * G * ρ₀ * (h + √(a² + z²) - √(a² + (h - z)²))`. -/
public theorem gravitationalForceZ_cylinder_below
    {a h G ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hz : z ≤ 0) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
          (p.2.2 - z) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (h + Real.sqrt (a ^ 2 + z ^ 2) - Real.sqrt (a ^ 2 + (h - z) ^ 2)) := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, hP2⟩
  rw [Problem4159.cart_Z_integral_eq a h z,
    gravitationalForceZ_cylinder_below_euclidean ha hh hP0 hP1 (by rwa [hP2]), hP2]

/-- Demidovich Problem 4159 (Cartesian `Z`-component inside or on the cylinder faces, `0 ≤ z ≤ h`):
`2 * π * G * ρ₀ * (h - 2 * z + √(a² + z²) - √(a² + (h - z)²))`. -/
public theorem gravitationalForceZ_cylinder_inside
    {a h G ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hz0 : 0 ≤ z) (hzh : z ≤ h) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
          (p.2.2 - z) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (h - 2 * z + Real.sqrt (a ^ 2 + z ^ 2) - Real.sqrt (a ^ 2 + (h - z) ^ 2)) := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, hP2⟩
  rw [Problem4159.cart_Z_integral_eq a h z,
    gravitationalForceZ_cylinder_inside_euclidean ha hh hP0 hP1 (by rwa [hP2]) (by rwa [hP2]),
    hP2]

/-- Demidovich Problem 4159 (Cartesian `Z`-component above the cylinder, `h ≤ z`):
`2 * π * G * ρ₀ * (-h + √(a² + z²) - √(a² + (h - z)²))`. -/
public theorem gravitationalForceZ_cylinder_above
    {a h G ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hz : h ≤ z) :
    G * ρ₀ *
        ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
          (p.2.2 - z) / (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) ^ 3 =
      2 * Real.pi * G * ρ₀ *
        (-h + Real.sqrt (a ^ 2 + z ^ 2) - Real.sqrt (a ^ 2 + (h - z) ^ 2)) := by
  rcases Problem4159.cartToEuc_coords 0 0 z with ⟨hP0, hP1, hP2⟩
  rw [Problem4159.cart_Z_integral_eq a h z,
    gravitationalForceZ_cylinder_above_euclidean ha hh hP0 hP1 (by rwa [hP2]), hP2]
