/-
Problem: Demidovich Problem 4157 (PDF p. 313 / book p. 301 — Multivariable Calculus)
Find the Newtonian gravitational potential of the homogeneous right circular cylinder
  V(a, h) : ξ² + η² ≤ a², 0 ≤ ζ ≤ h   (0 < a, 0 ≤ h)
of constant density ρ₀ ∈ ℝ at an axial point P(0, 0, z) (z ∈ ℝ):
  u(0, 0, z) = ∭_{V(a, h)} (ρ₀ / √(ξ² + η² + (ζ - z)²)) dξ dη dζ.

- Unified closed form (all z : ℝ):
  u(0, 0, z) = π ρ₀ [ (h - z) √(a² + (h - z)²) + z √(a² + z²)
                      + a² ln((h - z + √(a² + (h - z)²)) / (-z + √(a² + z²)))
                      - ((h - z) |h - z| + z |z|) ]
- Three explicit regions:
  - z ≤ 0:         last subtracted term is h * (h - 2 * z)
  - 0 ≤ z ≤ h:     last subtracted term is (h - z)^2 + z^2
  - h ≤ z:         last subtracted term is h * (2 * z - h)

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4157 — Gravitational Potential of a Homogeneous Cylinder (Axial Point)

Formalization of the Newtonian gravitational potential of the homogeneous cylinder
`V(a, h) : ξ² + η² ≤ a² ∧ 0 ≤ ζ ≤ h` (`0 < a`, `0 ≤ h`) of constant density `ρ₀ : ℝ` at an axial
point `P = (0, 0, z)` via:
1. Tonelli (`setLIntegral_prod`) in `ℝ≥0∞` slicing `ζ ∈ [0, h]` and the horizontal disk
   `ξ² + η² ≤ a²`, handling the `1 / r` singularity when `0 ≤ z ≤ h` and giving `IntegrableOn`.
2. 2D polar coordinates (`lintegral_comp_polarCoord_symm`) on each horizontal disk slice.
3. Explicit 1D `ζ`-integration split into `I₁ - I₂`:
   - `I₁ = ∫_0^h √(a² + (ζ - z)²) dζ` via hyperbolic-substitution FTC antiderivative.
   - `I₂ = ∫_0^h |ζ - z| dζ = ((h - z)|h - z| + z|z|) / 2` in the three regions.
4. Combined Euclidean (`EuclideanSpace ℝ (Fin 3)`) and Cartesian (`ℝ × ℝ × ℝ`) theorems.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set
open scoped ENNReal

namespace Problem4157

/-! ### Coordinate Equivalences and Domain Sets -/

private noncomputable def eucToSlice : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

private noncomputable def sliceToCart : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc

private noncomputable def cartToEuc : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  sliceToCart.symm.trans eucToSlice.symm

private lemma mp_eucToSlice : MeasurePreserving eucToSlice volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

private lemma mp_sliceToCart : MeasurePreserving sliceToCart volume volume :=
  volume_preserving_prodAssoc.comp Measure.measurePreserving_swap

private lemma mp_cartToEuc : MeasurePreserving cartToEuc volume volume :=
  mp_eucToSlice.symm.comp mp_sliceToCart.symm

private lemma eucToSlice_apply (v : EuclideanSpace ℝ (Fin 3)) :
    eucToSlice v = (v 2, (v 0, v 1)) := by
  simp only [eucToSlice, Fin.isValue]
  ext <;> rfl

private lemma eucToSlice_symm_coords (z x y : ℝ) :
    eucToSlice.symm (z, (x, y)) 0 = x ∧
      eucToSlice.symm (z, (x, y)) 1 = y ∧
      eucToSlice.symm (z, (x, y)) 2 = z := by
  have h := eucToSlice_apply (eucToSlice.symm (z, (x, y)))
  rw [eucToSlice.apply_symm_apply] at h
  rcases Prod.ext_iff.mp h with ⟨hz, hxy⟩
  rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
  exact ⟨hx.symm, hy.symm, hz.symm⟩

private lemma cartToEuc_coords (x y z : ℝ) :
    cartToEuc (x, y, z) 0 = x ∧
      cartToEuc (x, y, z) 1 = y ∧
      cartToEuc (x, y, z) 2 = z := by
  have hslice : sliceToCart.symm (x, y, z) = (z, (x, y)) := rfl
  change eucToSlice.symm (sliceToCart.symm (x, y, z)) 0 = x ∧
    eucToSlice.symm (sliceToCart.symm (x, y, z)) 1 = y ∧
    eucToSlice.symm (sliceToCart.symm (x, y, z)) 2 = z
  rw [hslice]
  exact eucToSlice_symm_coords z x y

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

private lemma eucToSlice_symm_preimage_cyl (a h : ℝ) :
    eucToSlice.symm ⁻¹' cylEuc a h = Set.Icc (0 : ℝ) h ×ˢ disk a := by
  ext ⟨ζ, ξ, η⟩
  rcases eucToSlice_symm_coords ζ ξ η with ⟨h0, h1, h2⟩
  simp only [Set.mem_preimage, cylEuc, disk, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq, h0, h1,
    h2]
  tauto

private lemma measurableSet_cylEuc (a h : ℝ) : MeasurableSet (cylEuc a h) := by
  have heq : cylEuc a h = eucToSlice ⁻¹' (Set.Icc (0 : ℝ) h ×ˢ disk a) := by
    rw [← eucToSlice_symm_preimage_cyl a h]
    ext v
    simp [Set.mem_preimage]
  rw [heq]
  exact (measurableSet_Icc.prod (measurableSet_disk a)).preimage eucToSlice.measurable

private lemma measurableSet_cylCart (a h : ℝ) : MeasurableSet (cylCart a h) :=
  (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2)
    continuous_const).measurableSet.inter
    ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).measurableSet.inter
      (isClosed_le (continuous_snd.comp continuous_snd) continuous_const).measurableSet)

/-! ### Step 1: Slicing `cylEuc a h` into `ζ ∈ [0, h]` and the Disk `ξ² + η² ≤ a²` -/

private noncomputable def sliceKernel (z : ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + (p.1 - z) ^ 2))

private lemma measurable_sliceKernel (z : ℝ) : Measurable (sliceKernel z) := by
  unfold sliceKernel
  fun_prop

private lemma lintegral_cyl_slice (a h : ℝ) (P : EuclideanSpace ℝ (Fin 3))
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    (∫⁻ v in cylEuc a h, ENNReal.ofReal (1 / ‖v - P‖)) =
      ∫⁻ ζ in Set.Icc (0 : ℝ) h,
        ∫⁻ q in disk a,
          ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - P 2) ^ 2)) := by
  have hcongr : ∀ p : ℝ × (ℝ × ℝ),
      ENNReal.ofReal (1 / ‖eucToSlice.symm p - P‖) = sliceKernel (P 2) p := by
    rintro ⟨ζ, ξ, η⟩
    rcases eucToSlice_symm_coords ζ ξ η with ⟨h0, h1, h2⟩
    have hdist : ‖eucToSlice.symm (ζ, ξ, η) - P‖ =
        Real.sqrt (ξ ^ 2 + η ^ 2 + (ζ - P 2) ^ 2) := by
      rw [norm_sub_euc, h0, h1, h2, hP0, hP1, sub_zero, sub_zero]
    dsimp only [sliceKernel]
    rw [hdist]
  have hS_meas : MeasurableSet (Set.Icc (0 : ℝ) h ×ˢ disk a) :=
    measurableSet_Icc.prod (measurableSet_disk a)
  calc
    (∫⁻ v in cylEuc a h, ENNReal.ofReal (1 / ‖v - P‖))
        = ∫⁻ p in Set.Icc (0 : ℝ) h ×ˢ disk a, sliceKernel (P 2) p := by
          rw [← mp_eucToSlice.symm.setLIntegral_comp_preimage_emb
            eucToSlice.symm.measurableEmbedding _ (cylEuc a h), eucToSlice_symm_preimage_cyl]
          exact setLIntegral_congr_fun hS_meas (fun p _ => hcongr p)
    _ = ∫⁻ ζ in Set.Icc (0 : ℝ) h, ∫⁻ q in disk a, sliceKernel (P 2) (ζ, q) :=
          setLIntegral_prod (sliceKernel (P 2)) (measurable_sliceKernel (P 2)).aemeasurable

/-! ### Step 2: 2D Polar Coordinates on Each Horizontal Disk -/

private lemma lintegral_radial_Ioc {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫⁻ r in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (r / Real.sqrt (r ^ 2 + c ^ 2))) =
      ENNReal.ofReal (Real.sqrt (a ^ 2 + c ^ 2) - |c|) := by
  by_cases hc : c = 0
  · subst hc
    have hcongr : Set.EqOn
        (fun r => ENNReal.ofReal (r / Real.sqrt (r ^ 2 + 0 ^ 2)))
        (fun _ => 1) (Set.Ioc 0 a) := by
      intro r hr
      dsimp only
      have hr_pos : 0 < r := hr.1
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr_pos.le, div_self hr_pos.ne',
        ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_one, Real.volume_Ioc,
      sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le, abs_zero, sub_zero]
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    let f : ℝ → ℝ := fun r => r / Real.sqrt (r ^ 2 + c ^ 2)
    have hcont : Continuous f := by
      refine Continuous.div continuous_id (Real.continuous_sqrt.comp (by fun_prop)) ?_
      intro r
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hint : IntegrableOn f (Set.Ioc 0 a) :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 a)] f := by
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => ?_)
      exact div_nonneg hr.1.le (Real.sqrt_nonneg _)
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + c ^ 2)) (f r) r := by
      intro r _
      have hpos : r ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < r ^ 2 + c ^ 2).ne'
      have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * r) r := by
        simpa using ((hasDerivAt_id r).pow 2).add_const (c ^ 2)
      have hsqrt := hinner.sqrt hpos
      refine hsqrt.congr_deriv ?_
      dsimp only [f]
      field_simp
    have hIoc_eq : ∫ r in Set.Ioc 0 a, f r = Real.sqrt (a ^ 2 + c ^ 2) - |c| := by
      rw [← intervalIntegral.integral_of_le ha.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.continuousOn.intervalIntegrable_of_Icc ha.le)]
      simp [Real.sqrt_sq_eq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hIoc_eq]

private lemma lintegral_disk_polar {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫⁻ q in disk a,
        ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + c ^ 2))) =
      ENNReal.ofReal (2 * Real.pi * (Real.sqrt (a ^ 2 + c ^ 2) - |c|)) := by
  let G : ℝ × ℝ → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + c ^ 2))
  let B : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) a ×ˢ Set.Ioo (-Real.pi) Real.pi
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 + c ^ 2))
  have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioo
  have hB_sub : B ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
  have hH_meas : Measurable H := by fun_prop
  have hcongr_polar : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • ((disk a).indicator G) (polarCoord.symm p) = B.indicator H p := by
    rintro ⟨r, θ⟩ hp
    rw [polarCoord_target, Set.mem_prod] at hp
    have hr_pos : 0 < r := hp.1
    have hpolar_sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc
        (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
            r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem_iff : polarCoord.symm (r, θ) ∈ disk a ↔ (r, θ) ∈ B := by
      simp only [disk, B, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc,
        hr_pos, true_and, hp.2, and_true, hpolar_sq]
      rw [sq_le_sq₀ hr_pos.le ha.le]
    by_cases hmem : (r, θ) ∈ B
    · have hmemD : polarCoord.symm (r, θ) ∈ disk a := hmem_iff.mpr hmem
      rw [Set.indicator_of_mem hmemD, Set.indicator_of_mem hmem]
      dsimp only [G, H]
      rw [polarCoord_symm_apply, smul_eq_mul, hpolar_sq,
        ← ENNReal.ofReal_mul hr_pos.le, mul_one_div]
    · have hmemD : polarCoord.symm (r, θ) ∉ disk a := fun h => hmem (hmem_iff.mp h)
      rw [Set.indicator_of_notMem hmemD, Set.indicator_of_notMem hmem, smul_zero]
  calc
    (∫⁻ q in disk a, G q)
        = ∫⁻ q, (disk a).indicator G q := (lintegral_indicator (measurableSet_disk a) _).symm
    _ = ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ((disk a).indicator G) (polarCoord.symm p) :=
          (lintegral_comp_polarCoord_symm ((disk a).indicator G)).symm
    _ = ∫⁻ p in polarCoord.target, B.indicator H p :=
          setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr_polar
    _ = ∫⁻ p in B ∩ polarCoord.target, H p := setLIntegral_indicator hB_meas _
    _ = ∫⁻ p in B, H p := by rw [Set.inter_eq_left.mpr hB_sub]
    _ = ∫⁻ r in Set.Ioc (0 : ℝ) a, ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r / Real.sqrt (r ^ 2 + c ^ 2)) :=
          setLIntegral_prod H hH_meas.aemeasurable
    _ = ∫⁻ r in Set.Ioc (0 : ℝ) a,
          ENNReal.ofReal (r / Real.sqrt (r ^ 2 + c ^ 2)) *
            volume (Set.Ioo (-Real.pi) Real.pi) := by
          refine setLIntegral_congr_fun measurableSet_Ioc (fun r _ => ?_)
          exact setLIntegral_const _ _
    _ = volume (Set.Ioo (-Real.pi) Real.pi) *
          ∫⁻ r in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (r / Real.sqrt (r ^ 2 + c ^ 2)) := by
          rw [lintegral_mul_const _ (by fun_prop : Measurable fun r : ℝ =>
            ENNReal.ofReal (r / Real.sqrt (r ^ 2 + c ^ 2))), mul_comm]
    _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Real.sqrt (a ^ 2 + c ^ 2) - |c|) := by
          rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, lintegral_radial_Ioc ha c]
    _ = ENNReal.ofReal (2 * Real.pi * (Real.sqrt (a ^ 2 + c ^ 2) - |c|)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]

/-! ### Step 3: Outer `ζ`-Integral on `[0, h]` -/

private lemma add_sqrt_add_sq_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    0 < u + Real.sqrt (a ^ 2 + u ^ 2) := by
  have hlt : |u| < Real.sqrt (a ^ 2 + u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs u]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_of_pos_left (u ^ 2) (sq_pos_of_pos ha))
  linarith [neg_le_abs u]

private lemma integral_I₁_eq {a : ℝ} (ha : 0 < a) (h z : ℝ) :
    ∫ ζ in (0 : ℝ)..h, Real.sqrt (a ^ 2 + (ζ - z) ^ 2) =
      ((h - z) * Real.sqrt (a ^ 2 + (h - z) ^ 2) + z * Real.sqrt (a ^ 2 + z ^ 2) +
        a ^ 2 * Real.log
          ((h - z + Real.sqrt (a ^ 2 + (h - z) ^ 2)) / (-z + Real.sqrt (a ^ 2 + z ^ 2)))) /
        2 := by
  let s : ℝ → ℝ := fun ζ => Real.sqrt (a ^ 2 + (ζ - z) ^ 2)
  let F : ℝ → ℝ := fun ζ =>
    (ζ - z) / 2 * s ζ + a ^ 2 / 2 * Real.log (ζ - z + s ζ)
  have hcont : Continuous s := by fun_prop
  have hderiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) h, HasDerivAt F (s ζ) ζ := by
    intro ζ _
    have hw_pos : 0 < a ^ 2 + (ζ - z) ^ 2 := by positivity
    have hs_pos : 0 < s ζ := Real.sqrt_pos.mpr hw_pos
    have hs2 : s ζ ^ 2 = a ^ 2 + (ζ - z) ^ 2 := Real.sq_sqrt hw_pos.le
    have hg_pos : 0 < ζ - z + s ζ := add_sqrt_add_sq_pos ha (ζ - z)
    have hu : HasDerivAt (fun t : ℝ => t - z) 1 ζ := (hasDerivAt_id ζ).sub_const z
    have hw : HasDerivAt (fun t : ℝ => a ^ 2 + (t - z) ^ 2) (2 * (ζ - z)) ζ := by
      have hsq : HasDerivAt (fun t : ℝ => (t - z) ^ 2) (2 * (ζ - z)) ζ := by
        convert hu.pow 2 using 1
        ring
      simpa using (hasDerivAt_const ζ (a ^ 2)).fun_add hsq
    have hs : HasDerivAt s (2 * (ζ - z) / (2 * s ζ)) ζ := hw.sqrt hw_pos.ne'
    have hterm1 : HasDerivAt (fun t : ℝ => (t - z) / 2 * s t)
        (1 / 2 * s ζ + (ζ - z) / 2 * (2 * (ζ - z) / (2 * s ζ))) ζ :=
      (hu.div_const 2).mul hs
    have hlog_arg : HasDerivAt (fun t : ℝ => t - z + s t) (1 + 2 * (ζ - z) / (2 * s ζ)) ζ :=
      hu.fun_add hs
    have hterm2 : HasDerivAt (fun t : ℝ => a ^ 2 / 2 * Real.log (t - z + s t))
        (a ^ 2 / 2 * ((1 + 2 * (ζ - z) / (2 * s ζ)) / (ζ - z + s ζ))) ζ :=
      (hlog_arg.log hg_pos.ne').const_mul (a ^ 2 / 2)
    refine (hterm1.fun_add hterm2).congr_deriv ?_
    have hlog_simp : (1 + 2 * (ζ - z) / (2 * s ζ)) / (ζ - z + s ζ) = 1 / s ζ := by
      field_simp [hs_pos.ne', hg_pos.ne']
      ring
    rw [hlog_simp]
    field_simp [hs_pos.ne']
    linarith [hs2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 h)]
  have hlog1 : h - z + Real.sqrt (a ^ 2 + (h - z) ^ 2) ≠ 0 :=
    (add_sqrt_add_sq_pos ha (h - z)).ne'
  have hlog0 : -z + Real.sqrt (a ^ 2 + z ^ 2) ≠ 0 := by
    simpa [neg_sq] using (add_sqrt_add_sq_pos ha (-z)).ne'
  dsimp only [F, s]
  rw [zero_sub, neg_sq, Real.log_div hlog1 hlog0]
  ring

private lemma abs_term_below {h z : ℝ} (hz : z ≤ 0) (hh : 0 ≤ h) :
    (h - z) * |h - z| + z * |z| = h * (h - 2 * z) := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos hz]
  ring

private lemma abs_term_inside {h z : ℝ} (hz0 : 0 ≤ z) (hzh : z ≤ h) :
    (h - z) * |h - z| + z * |z| = (h - z) ^ 2 + z ^ 2 := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg hz0]
  ring

private lemma abs_term_above {h z : ℝ} (hz : h ≤ z) (hh : 0 ≤ h) :
    (h - z) * |h - z| + z * |z| = h * (2 * z - h) := by
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (hh.trans hz)]
  ring

private lemma integral_sub_linear_eq (z u v : ℝ) :
    ∫ ζ in u..v, (ζ - z) = ((v - z) ^ 2 - (u - z) ^ 2) / 2 := by
  have hderiv : ∀ ζ ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ => t ^ 2 / 2 - z * t) (ζ - z) ζ := by
    intro ζ _
    have ht2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ζ ζ := by
      simpa [mul_comm] using (((hasDerivAt_id ζ).pow 2).div_const (2 : ℝ))
    simpa using ht2.fun_sub ((hasDerivAt_id ζ).const_mul z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => t - z).intervalIntegrable u v)]
  ring

private lemma integral_linear_sub_eq (z u v : ℝ) :
    ∫ ζ in u..v, (z - ζ) = ((z - u) ^ 2 - (z - v) ^ 2) / 2 := by
  have hderiv : ∀ ζ ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ => z * t - t ^ 2 / 2) (z - ζ) ζ := by
    intro ζ _
    have ht2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ζ ζ := by
      simpa [mul_comm] using (((hasDerivAt_id ζ).pow 2).div_const (2 : ℝ))
    simpa using ((hasDerivAt_id ζ).const_mul z).fun_sub ht2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => z - t).intervalIntegrable u v)]
  ring

private lemma integral_I₂_eq {h : ℝ} (hh : 0 ≤ h) (z : ℝ) :
    ∫ ζ in (0 : ℝ)..h, |ζ - z| = ((h - z) * |h - z| + z * |z|) / 2 := by
  have hcont : Continuous (fun ζ : ℝ => |ζ - z|) := by fun_prop
  rcases le_total z 0 with hz0 | hz0
  · have hcongr : Set.EqOn (fun ζ => |ζ - z|) (fun ζ => ζ - z) (Set.uIcc 0 h) := by
      intro ζ hζ
      rw [Set.uIcc_of_le hh] at hζ
      exact abs_of_nonneg (by linarith [hζ.1])
    rw [intervalIntegral.integral_congr hcongr, integral_sub_linear_eq, abs_term_below hz0 hh]
    ring
  · rcases le_total z h with hzh | hhz
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 z) (hcont.intervalIntegrable z h)]
      have hleft_eq : Set.EqOn (fun ζ => |ζ - z|) (fun ζ => z - ζ) (Set.uIcc 0 z) := by
        intro ζ hζ
        rw [Set.uIcc_of_le hz0] at hζ
        dsimp only
        rw [abs_of_nonpos (by linarith [hζ.2])]
        ring
      have hright_eq : Set.EqOn (fun ζ => |ζ - z|) (fun ζ => ζ - z) (Set.uIcc z h) := by
        intro ζ hζ
        rw [Set.uIcc_of_le hzh] at hζ
        exact abs_of_nonneg (by linarith [hζ.1])
      rw [intervalIntegral.integral_congr hleft_eq, intervalIntegral.integral_congr hright_eq,
        integral_linear_sub_eq, integral_sub_linear_eq, abs_term_inside hz0 hzh]
      ring
    · have hcongr : Set.EqOn (fun ζ => |ζ - z|) (fun ζ => z - ζ) (Set.uIcc 0 h) := by
        intro ζ hζ
        rw [Set.uIcc_of_le hh] at hζ
        dsimp only
        rw [abs_of_nonpos (by linarith [hζ.2])]
        ring
      rw [intervalIntegral.integral_congr hcongr, integral_linear_sub_eq, abs_term_above hhz hh]
      ring

private noncomputable def cylPotentialUnit (a h z : ℝ) : ℝ :=
  Real.pi *
    ((h - z) * Real.sqrt (a ^ 2 + (h - z) ^ 2) + z * Real.sqrt (a ^ 2 + z ^ 2) +
      a ^ 2 * Real.log
        ((h - z + Real.sqrt (a ^ 2 + (h - z) ^ 2)) / (-z + Real.sqrt (a ^ 2 + z ^ 2))) -
      ((h - z) * |h - z| + z * |z|))

private lemma zeta_integral_eq {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    ∫ ζ in Set.Icc (0 : ℝ) h,
        (2 * Real.pi * (Real.sqrt (a ^ 2 + (ζ - z) ^ 2) - |ζ - z|)) =
      cylPotentialUnit a h z := by
  let f₁ : ℝ → ℝ := fun ζ => Real.sqrt (a ^ 2 + (ζ - z) ^ 2)
  let f₂ : ℝ → ℝ := fun ζ => |ζ - z|
  have hcont_f₁ : Continuous f₁ := by fun_prop
  have hcont_f₂ : Continuous f₂ := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hcont_f₁.intervalIntegrable 0 h)
      (hcont_f₂.intervalIntegrable 0 h)]
  dsimp only [f₁, f₂, cylPotentialUnit]
  rw [integral_I₁_eq ha h z, integral_I₂_eq hh z]
  ring

private lemma abs_sub_le_sqrt_add_sq (a z ζ : ℝ) :
    |ζ - z| ≤ Real.sqrt (a ^ 2 + (ζ - z) ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs (ζ - z)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])

private lemma cylPotentialUnit_nonneg {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    0 ≤ cylPotentialUnit a h z := by
  rw [← zeta_integral_eq ha hh z]
  refine setIntegral_nonneg measurableSet_Icc (fun ζ _ => ?_)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (abs_sub_le_sqrt_add_sq a z ζ))

private lemma lintegral_zeta_eq {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    (∫⁻ ζ in Set.Icc (0 : ℝ) h,
        ENNReal.ofReal (2 * Real.pi * (Real.sqrt (a ^ 2 + (ζ - z) ^ 2) - |ζ - z|))) =
      ENNReal.ofReal (cylPotentialUnit a h z) := by
  let g : ℝ → ℝ := fun ζ => 2 * Real.pi * (Real.sqrt (a ^ 2 + (ζ - z) ^ 2) - |ζ - z|)
  have hg_cont : ContinuousOn g (Set.Icc 0 h) := by fun_prop
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) h)] g := by
    refine ae_of_all _ (fun ζ => ?_)
    dsimp only [g]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (abs_sub_le_sqrt_add_sq a z ζ))
  rw [← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc hg_nn,
    zeta_integral_eq ha hh z]

/-! ### Main Evaluation in Euclidean Space and Cartesian `ℝ³` -/

private lemma lintegral_cyl_euclidean {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    (∫⁻ v in cylEuc a h, ENNReal.ofReal (1 / ‖v - P‖)) =
      ENNReal.ofReal (cylPotentialUnit a h (P 2)) := by
  calc
    (∫⁻ v in cylEuc a h, ENNReal.ofReal (1 / ‖v - P‖))
        = ∫⁻ ζ in Set.Icc (0 : ℝ) h,
            ∫⁻ q in disk a,
              ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - P 2) ^ 2)) :=
          lintegral_cyl_slice a h P hP0 hP1
    _ = ∫⁻ ζ in Set.Icc (0 : ℝ) h,
          ENNReal.ofReal (2 * Real.pi * (Real.sqrt (a ^ 2 + (ζ - P 2) ^ 2) - |ζ - P 2|)) := by
          refine setLIntegral_congr_fun measurableSet_Icc (fun ζ _ => lintegral_disk_polar ha _)
    _ = ENNReal.ofReal (cylPotentialUnit a h (P 2)) := lintegral_zeta_eq ha hh (P 2)

private lemma integrableOn_inv_cyl_euclidean {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => 1 / ‖v - P‖) (cylEuc a h) := by
  refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp ?_
  · exact (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) =>
      1 / ‖v - P‖).aestronglyMeasurable
  · exact ae_of_all _ (fun v => by positivity)
  · rw [lintegral_cyl_euclidean ha hh hP0 hP1]
    exact ENNReal.ofReal_ne_top

private lemma integral_cyl_euclidean {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (ρ₀ : ℝ)
    {P : EuclideanSpace ℝ (Fin 3)} (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    ∫ v in cylEuc a h, ρ₀ / ‖v - P‖ = ρ₀ * cylPotentialUnit a h (P 2) := by
  have h1_val : ∫ v in cylEuc a h, 1 / ‖v - P‖ = cylPotentialUnit a h (P 2) := by
    have hnn : 0 ≤ᵐ[volume.restrict (cylEuc a h)]
        (fun v : EuclideanSpace ℝ (Fin 3) => 1 / ‖v - P‖) :=
      ae_of_all _ (fun v => by positivity)
    have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) => 1 / ‖v - P‖)
        (volume.restrict (cylEuc a h)) :=
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) =>
        1 / ‖v - P‖).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_cyl_euclidean ha hh hP0 hP1,
      ENNReal.toReal_ofReal (cylPotentialUnit_nonneg ha hh (P 2))]
  calc
    ∫ v in cylEuc a h, ρ₀ / ‖v - P‖
        = ∫ v in cylEuc a h, ρ₀ * (1 / ‖v - P‖) := by simp_rw [mul_one_div]
    _ = ρ₀ * ∫ v in cylEuc a h, 1 / ‖v - P‖ := MeasureTheory.integral_const_mul ρ₀ _
    _ = ρ₀ * cylPotentialUnit a h (P 2) := by rw [h1_val]

end Problem4157

/-! ### Public Theorems (Euclidean Space Form) -/

/-- Integrability of the gravitational potential kernel `ρ₀ / ‖v - P‖` on the homogeneous cylinder
`v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h` for `0 < a`, `0 ≤ h`, and an axial point
`P` (`P 0 = 0`, `P 1 = 0`). -/
public theorem integrableOn_gravitationalPotential_cylinder_euclidean
    {a h ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => ρ₀ / ‖v - P‖)
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h} :=
  ((Problem4157.integrableOn_inv_cyl_euclidean ha hh hP0 hP1).const_mul ρ₀).congr
    (ae_of_all _ fun _ => mul_one_div ρ₀ _)

/-- Demidovich Problem 4157 (Euclidean unified form for any axial point `P` with `P 0 = 0`,
`P 1 = 0`):
`∫ v in cyl, ρ₀ / ‖v - P‖ = π * ρ₀ * ((h - P 2) √(a² + (h - P 2)²) + P 2 √(a² + (P 2)²) +`
`a² ln((h - P 2 + √(a² + (h - P 2)²)) / (-P 2 + √(a² + (P 2)²))) - ((h - P 2)|h - P 2| +`
`P 2 |P 2|))`. -/
public theorem gravitationalPotential_cylinder_euclidean
    {a h ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
        ρ₀ / ‖v - P‖ =
      Real.pi * ρ₀ *
        ((h - P 2) * Real.sqrt (a ^ 2 + (h - P 2) ^ 2) +
          P 2 * Real.sqrt (a ^ 2 + P 2 ^ 2) +
          a ^ 2 * Real.log
            ((h - P 2 + Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) /
              (-P 2 + Real.sqrt (a ^ 2 + P 2 ^ 2))) -
          ((h - P 2) * |h - P 2| + P 2 * |P 2|)) := by
  change ∫ v in Problem4157.cylEuc a h, ρ₀ / ‖v - P‖ = _
  rw [Problem4157.integral_cyl_euclidean ha hh ρ₀ hP0 hP1]
  dsimp only [Problem4157.cylPotentialUnit]
  ring

/-- Demidovich Problem 4157 (Euclidean form below the cylinder, `P 2 ≤ 0`):
the subtracted `|·|` term simplifies to `h * (h - 2 * P 2)`. -/
public theorem gravitationalPotential_cylinder_below_euclidean
    {a h ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hz : P 2 ≤ 0) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
        ρ₀ / ‖v - P‖ =
      Real.pi * ρ₀ *
        ((h - P 2) * Real.sqrt (a ^ 2 + (h - P 2) ^ 2) +
          P 2 * Real.sqrt (a ^ 2 + P 2 ^ 2) +
          a ^ 2 * Real.log
            ((h - P 2 + Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) /
              (-P 2 + Real.sqrt (a ^ 2 + P 2 ^ 2))) -
          h * (h - 2 * P 2)) := by
  rw [gravitationalPotential_cylinder_euclidean ha hh hP0 hP1,
    Problem4157.abs_term_below hz hh]

/-- Demidovich Problem 4157 (Euclidean form inside or on the cylinder faces, `0 ≤ P 2 ≤ h`):
the subtracted `|·|` term simplifies to `(h - P 2) ^ 2 + P 2 ^ 2`. -/
public theorem gravitationalPotential_cylinder_inside_euclidean
    {a h ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hz0 : 0 ≤ P 2) (hzh : P 2 ≤ h) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
        ρ₀ / ‖v - P‖ =
      Real.pi * ρ₀ *
        ((h - P 2) * Real.sqrt (a ^ 2 + (h - P 2) ^ 2) +
          P 2 * Real.sqrt (a ^ 2 + P 2 ^ 2) +
          a ^ 2 * Real.log
            ((h - P 2 + Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) /
              (-P 2 + Real.sqrt (a ^ 2 + P 2 ^ 2))) -
          ((h - P 2) ^ 2 + P 2 ^ 2)) := by
  rw [gravitationalPotential_cylinder_euclidean ha hh hP0 hP1,
    Problem4157.abs_term_inside hz0 hzh]

/-- Demidovich Problem 4157 (Euclidean form above the cylinder, `h ≤ P 2`):
the subtracted `|·|` term simplifies to `h * (2 * P 2 - h)`. -/
public theorem gravitationalPotential_cylinder_above_euclidean
    {a h ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {P : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hz : h ≤ P 2) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
        ρ₀ / ‖v - P‖ =
      Real.pi * ρ₀ *
        ((h - P 2) * Real.sqrt (a ^ 2 + (h - P 2) ^ 2) +
          P 2 * Real.sqrt (a ^ 2 + P 2 ^ 2) +
          a ^ 2 * Real.log
            ((h - P 2 + Real.sqrt (a ^ 2 + (h - P 2) ^ 2)) /
              (-P 2 + Real.sqrt (a ^ 2 + P 2 ^ 2))) -
          h * (2 * P 2 - h)) := by
  rw [gravitationalPotential_cylinder_euclidean ha hh hP0 hP1,
    Problem4157.abs_term_above hz hh]

/-! ### Cartesian `ℝ × ℝ × ℝ` Form -/

namespace Problem4157

private lemma cart_preimage_cyl (a h : ℝ) :
    cartToEuc ⁻¹' cylEuc a h = cylCart a h := by
  ext ⟨ξ, η, ζ⟩
  rcases cartToEuc_coords ξ η ζ with ⟨h0, h1, h2⟩
  simp only [Set.mem_preimage, cylEuc, cylCart, Set.mem_ofPred_eq, h0, h1, h2]

private lemma cart_dist_axial (z : ℝ) (p : ℝ × ℝ × ℝ) :
    ‖cartToEuc p - cartToEuc (0, 0, z)‖ =
      Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2) := by
  rcases cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, hp1, hp2⟩
  rcases cartToEuc_coords 0 0 z with ⟨hx0, hx1, hx2⟩
  rw [norm_sub_euc, hp0, hp1, hp2, hx0, hx1, hx2, sub_zero, sub_zero]

private lemma cart_cyl_integral_bridge (a h ρ₀ z : ℝ) :
    (∫ p in cylCart a h, ρ₀ / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) =
      ∫ v in cylEuc a h, ρ₀ / ‖v - cartToEuc (0, 0, z)‖ := by
  rw [← cart_preimage_cyl a h]
  simp_rw [← cart_dist_axial z]
  exact mp_cartToEuc.setIntegral_preimage_emb cartToEuc.measurableEmbedding
    (fun v => ρ₀ / ‖v - cartToEuc (0, 0, z)‖) (cylEuc a h)

end Problem4157

/-- Integrability of the Cartesian gravitational kernel on `{ξ² + η² ≤ a² ∧ 0 ≤ ζ ≤ h}` for
`0 < a`, `0 ≤ h`, `ρ₀ : ℝ`, and axial point `(0, 0, z)`. -/
public theorem integrableOn_gravitationalPotential_cylinder
    {a h ρ₀ : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (z : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ => ρ₀ / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2))
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h} := by
  rcases Problem4157.cartToEuc_coords 0 0 z with ⟨hP0, hP1, _⟩
  have heuc := integrableOn_gravitationalPotential_cylinder_euclidean (ρ₀ := ρ₀) ha hh hP0 hP1
  have hcomp := (Problem4157.mp_cartToEuc.integrableOn_comp_preimage
    Problem4157.cartToEuc.measurableEmbedding
    (f := fun v : EuclideanSpace ℝ (Fin 3) => ρ₀ / ‖v - Problem4157.cartToEuc (0, 0, z)‖)
    (s := Problem4157.cylEuc a h)).mpr heuc
  rw [Problem4157.cart_preimage_cyl a h] at hcomp
  refine hcomp.congr_fun ?_ (Problem4157.measurableSet_cylCart a h)
  intro p _
  simp [Function.comp_apply, Problem4157.cart_dist_axial]

/-- Demidovich Problem 4157 (Cartesian unified form for all `z : ℝ`):
`∭_{ξ² + η² ≤ a², 0 ≤ ζ ≤ h} (ρ₀ / √(ξ² + η² + (ζ - z)²)) dξ dη dζ =`
`π ρ₀ [(h - z) √(a² + (h - z)²) + z √(a² + z²) +`
`a² ln((h - z + √(a² + (h - z)²)) / (-z + √(a² + z²))) - ((h - z)|h - z| + z|z|)]`. -/
public theorem gravitationalPotential_cylinder
    {a h ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
      ρ₀ / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) =
    Real.pi * ρ₀ *
      ((h - z) * Real.sqrt (a ^ 2 + (h - z) ^ 2) + z * Real.sqrt (a ^ 2 + z ^ 2) +
        a ^ 2 * Real.log
          ((h - z + Real.sqrt (a ^ 2 + (h - z) ^ 2)) / (-z + Real.sqrt (a ^ 2 + z ^ 2))) -
        ((h - z) * |h - z| + z * |z|)) := by
  rcases Problem4157.cartToEuc_coords 0 0 z with ⟨hP0, hP1, hP2⟩
  change ∫ p in Problem4157.cylCart a h, _ = _
  rw [Problem4157.cart_cyl_integral_bridge a h ρ₀ z]
  change ∫ v in {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ v 2 ∧ v 2 ≤ h},
      ρ₀ / ‖v - Problem4157.cartToEuc (0, 0, z)‖ = _
  rw [gravitationalPotential_cylinder_euclidean ha hh hP0 hP1, hP2]

/-- Demidovich Problem 4157 (Cartesian form below the cylinder, `z ≤ 0`):
last subtracted term is `h * (h - 2 * z)`. -/
public theorem gravitationalPotential_cylinder_below
    {a h ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hz : z ≤ 0) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
      ρ₀ / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) =
    Real.pi * ρ₀ *
      ((h - z) * Real.sqrt (a ^ 2 + (h - z) ^ 2) + z * Real.sqrt (a ^ 2 + z ^ 2) +
        a ^ 2 * Real.log
          ((h - z + Real.sqrt (a ^ 2 + (h - z) ^ 2)) / (-z + Real.sqrt (a ^ 2 + z ^ 2))) -
        h * (h - 2 * z)) := by
  rw [gravitationalPotential_cylinder ha hh, Problem4157.abs_term_below hz hh]

/-- Demidovich Problem 4157 (Cartesian form inside or on the cylinder faces, `0 ≤ z ≤ h`):
last subtracted term is `(h - z) ^ 2 + z ^ 2`. -/
public theorem gravitationalPotential_cylinder_inside
    {a h ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hz0 : 0 ≤ z) (hzh : z ≤ h) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
      ρ₀ / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) =
    Real.pi * ρ₀ *
      ((h - z) * Real.sqrt (a ^ 2 + (h - z) ^ 2) + z * Real.sqrt (a ^ 2 + z ^ 2) +
        a ^ 2 * Real.log
          ((h - z + Real.sqrt (a ^ 2 + (h - z) ^ 2)) / (-z + Real.sqrt (a ^ 2 + z ^ 2))) -
        ((h - z) ^ 2 + z ^ 2)) := by
  rw [gravitationalPotential_cylinder ha hh, Problem4157.abs_term_inside hz0 hzh]

/-- Demidovich Problem 4157 (Cartesian form above the cylinder, `h ≤ z`):
last subtracted term is `h * (2 * z - h)`. -/
public theorem gravitationalPotential_cylinder_above
    {a h ρ₀ z : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hz : h ≤ z) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ a ^ 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h},
      ρ₀ / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - z) ^ 2)) =
    Real.pi * ρ₀ *
      ((h - z) * Real.sqrt (a ^ 2 + (h - z) ^ 2) + z * Real.sqrt (a ^ 2 + z ^ 2) +
        a ^ 2 * Real.log
          ((h - z + Real.sqrt (a ^ 2 + (h - z) ^ 2)) / (-z + Real.sqrt (a ^ 2 + z ^ 2))) -
        h * (2 * z - h)) := by
  rw [gravitationalPotential_cylinder ha hh, Problem4157.abs_term_above hz hh]

