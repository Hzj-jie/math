/-
Problem: Demidovich Problem 3830 (PDF p. 286 / book p. 274 — Ch. VII §3 Differentiation and
Integration Under the Integral Sign)
Using the Gaussian formula (for x > 0):
  1 / √x = (2 / √π) ∫₀⁺∞ e^{-x y²} dy,
evaluate the Fresnel integrals:
  ∫₀⁺∞ sin(x²) dx = (1 / 2) ∫₀⁺∞ (sin x / √x) dx = √(π / 8),
  ∫₀⁺∞ cos(x²) dx = (1 / 2) ∫₀⁺∞ (cos x / √x) dx = √(π / 8).

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 3830 — Evaluation of the Fresnel Integrals

Formalization of Demidovich Problem 3830 following the 5-step plan:
1. **Gaussian identity (`x > 0`)**:
   `1 / Real.sqrt x = (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-x * y ^ 2)`.
2. **Quadratic substitution (`T ≥ 0`)**:
   `∫ x in (0 : ℝ)..T, Real.sin (x ^ 2) = (1 / 2) * ∫ x in (0 : ℝ)..(T ^ 2), Real.sin x / √x`
   and the corresponding cosine identity.
3. **Rational integrals on `(0, +∞)`**:
   - Symmetry via `y = 1 / t`:
     `∫ y in Set.Ioi 0, 1 / (1 + y ^ 4) = ∫ y in Set.Ioi 0, y² / (1 + y ^ 4)`.
   - Sum via `u = y - 1 / y`:
     `∫ y in Set.Ioi 0, (1 + y²) / (1 + y ^ 4) = ∫ u, 1 / (u² + 2) = π / √2`.
   - Hence both equal `π / (2 * √2)`.
4. **Finite-strip Fubini on `(0, R) × (0, +∞)` (`R ≥ 0`) and exact IBP primitives**:
   Because `e^{-x y²} sin x` and `e^{-x y²} cos x` are not globally integrable on `(0, +∞)²`, Fubini
   is justified rigorously on `(0, R) × (0, +∞)` (bounded in norm by `e^{-x y²}` with product
   integral `√(π R) < ∞`), and exact integration-by-parts primitives evaluate `∫ x in 0..R`.
5. **Dominated convergence (`R → +∞`, `T → +∞`)**:
   Both remainders are dominated on `(0, +∞)` by the integrable function `(1 + y²) / (1 + y ^ 4)`,
   yielding all four improper Fresnel limits `√(π / 8)` plus sequential corollaries for
   `Problem4167`.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter intervalIntegral
open scoped Real

namespace Problem3830

/-! ### Step 1: Gaussian Identity -/

/-- Gaussian integral identity for `x > 0`:
`1 / Real.sqrt x = (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-x * y ^ 2)`. -/
public theorem gaussian_inv_sqrt_problem3830 {x : ℝ} (hx : 0 < x) :
    1 / Real.sqrt x =
      (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-x * y ^ 2) := by
  rw [integral_gaussian_Ioi x, Real.sqrt_div Real.pi_pos.le x]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hpi, hx0]

/-! ### Step 2: Quadratic Substitution on `[0, T]` -/

private lemma integral_comp_sq_eq_half (φ : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in (0 : ℝ)..T, φ (x ^ 2) =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(T ^ 2), φ u / Real.sqrt u := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le (sq_nonneg T)]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  let f : ℝ → ℝ := fun x => x ^ 2
  have hf' : ∀ x ∈ Set.Ioo (0 : ℝ) T, HasDerivWithinAt f (2 * x) (Set.Ioo 0 T) x := by
    intro x _
    exact ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) T) := fun x hx y hy hxy =>
    (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy
  have him : f '' Set.Ioo (0 : ℝ) T = Set.Ioo 0 (T ^ 2) := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sq_pos_of_pos hx.1, pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num)⟩
    · intro hu
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1, (Real.sqrt_lt' hT_pos).mpr hu.2⟩, ?_⟩
      exact Real.sq_sqrt hu.1.le
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf' hinj
    (fun u => φ u / Real.sqrt u)
  rw [him] at hsub
  have heq : (∫ x in Set.Ioo (0 : ℝ) T, |2 * x| • (φ (f x) / Real.sqrt (f x))) =
      2 * ∫ x in Set.Ioo (0 : ℝ) T, φ (x ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have hx_pos : 0 < x := hx.1
    rw [smul_eq_mul, abs_of_pos (by linarith)]
    dsimp [f]
    rw [Real.sqrt_sq hx_pos.le]
    have hx0 : x ≠ 0 := hx_pos.ne'
    field_simp [hx0]
  rw [hsub, heq]
  ring

/-- Quadratic substitution for `sin` (`T ≥ 0`):
`∫ x in (0 : ℝ)..T, Real.sin (x ^ 2) = (1 / 2) * ∫ x in (0 : ℝ)..(T ^ 2), Real.sin x / √x`. -/
public theorem integral_sin_sq_eq_half_problem3830 {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in (0 : ℝ)..T, Real.sin (x ^ 2) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(T ^ 2), Real.sin x / Real.sqrt x :=
  integral_comp_sq_eq_half Real.sin hT

/-- Quadratic substitution for `cos` (`T ≥ 0`):
`∫ x in (0 : ℝ)..T, Real.cos (x ^ 2) = (1 / 2) * ∫ x in (0 : ℝ)..(T ^ 2), Real.cos x / √x`. -/
public theorem integral_cos_sq_eq_half_problem3830 {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in (0 : ℝ)..T, Real.cos (x ^ 2) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(T ^ 2), Real.cos x / Real.sqrt x :=
  integral_comp_sq_eq_half Real.cos hT

/-! ### Step 3: Rational Integrals via `y = 1 / t` and `u = y - 1 / y` -/

private lemma integrable_inv_sq_add_two :
    Integrable (fun u : ℝ => (1 : ℝ) / (u ^ 2 + 2)) := by
  have hcomp : Integrable (fun u : ℝ => (1 + ((Real.sqrt 2)⁻¹ * u) ^ 2)⁻¹) := by
    have hs : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (integrable_comp_smul_iff volume (fun t : ℝ => (1 + t ^ 2)⁻¹) hs).mpr
      integrable_inv_one_add_sq
  have hcomp' : (fun u : ℝ => (1 : ℝ) / (u ^ 2 + 2)) =
      fun u => (1 / 2 : ℝ) * (1 + ((Real.sqrt 2)⁻¹ * u) ^ 2)⁻¹ := by
    ext u
    have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    rw [hsq]
    ring
  rw [hcomp']
  exact hcomp.const_mul (1 / 2 : ℝ)

private lemma integral_inv_sq_add_two :
    ∫ u : ℝ, (1 : ℝ) / (u ^ 2 + 2) = Real.pi / Real.sqrt 2 := by
  have h : (fun u : ℝ => (1 : ℝ) / (u ^ 2 + 2)) =
      fun u => (1 / 2 : ℝ) * (1 + (u / Real.sqrt 2) ^ 2)⁻¹ := by
    ext u
    have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    rw [hsq]
    ring
  rw [h, MeasureTheory.integral_const_mul,
    Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) (Real.sqrt 2)]
  rw [integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Inversion symmetry via `y = 1 / t` on `(0, +∞)`:
`∫ y in Set.Ioi (0 : ℝ), 1 / (1 + y ^ 4) = ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (1 + y ^ 4)`. -/
public theorem integral_inv_one_add_pow_four_eq_problem3830 :
    ∫ y in Set.Ioi (0 : ℝ), (1 : ℝ) / (1 + y ^ 4) =
      ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (1 + y ^ 4) := by
  let f : ℝ → ℝ := fun t => t⁻¹
  have hf' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (-(t ^ 2)⁻¹) (Set.Ioi 0) t := by
    intro t ht
    exact (hasDerivAt_inv ht.ne').hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := fun _ _ _ _ h => inv_inj.mp h
  have him : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact inv_pos.mpr ht
    · intro hy
      exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj
    (fun y : ℝ => (1 : ℝ) / (1 + y ^ 4))
  rw [him] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : t ≠ 0 := ht.ne'
  have htpos : 0 < (t ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos ht)
  rw [smul_eq_mul, abs_neg, abs_of_pos htpos]
  dsimp [f]
  have h4 : (1 + t ^ 4 : ℝ) ≠ 0 := by positivity
  field_simp [ht0, h4]
  ring

private lemma sub_inv_image_Ioi :
    (fun y : ℝ => y - y⁻¹) '' Set.Ioi (0 : ℝ) = Set.univ := by
  ext u
  refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
  have hlt : |u| < Real.sqrt (u ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs u]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  have hu_lt : -u < Real.sqrt (u ^ 2 + 4) := (neg_le_abs u).trans_lt hlt
  let y : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
  have hy_pos : 0 < y := by
    change 0 < (u + Real.sqrt (u ^ 2 + 4)) / 2
    linarith
  refine ⟨y, hy_pos, ?_⟩
  have hsq : Real.sqrt (u ^ 2 + 4) ^ 2 = u ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hy_inv : y⁻¹ = (-u + Real.sqrt (u ^ 2 + 4)) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [y]
    nlinarith [hsq]
  change y - y⁻¹ = u
  rw [hy_inv]
  dsimp [y]
  ring

private lemma sub_inv_deriv_and_inj :
    (∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => y - y⁻¹) (1 + 1 / y ^ 2) (Set.Ioi 0) y) ∧
    Set.InjOn (fun y : ℝ => y - y⁻¹) (Set.Ioi (0 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    exact (((hasDerivAt_id y).sub (hasDerivAt_inv hy.ne')).congr_deriv
      (by simp [div_eq_mul_inv, sub_neg_eq_add])).hasDerivWithinAt
  · intro a ha b hb hab
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    have h0 : (a - b) * (1 + (a * b)⁻¹) = 0 := by
      field_simp [ha0.ne', hb0.ne'] at hab ⊢
      linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · have hpos : 0 < 1 + (a * b)⁻¹ := by positivity
      linarith

/-- Evaluation of the sum integral via `u = y - 1 / y` on `(0, +∞)`:
`∫ y in Set.Ioi (0 : ℝ), (1 + y ^ 2) / (1 + y ^ 4) = Real.pi / Real.sqrt 2`. -/
public theorem integral_one_add_sq_div_one_add_pow_four_problem3830 :
    ∫ y in Set.Ioi (0 : ℝ), (1 + y ^ 2) / (1 + y ^ 4) = Real.pi / Real.sqrt 2 := by
  rcases sub_inv_deriv_and_inj with ⟨hf', hinj⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj
    (fun u : ℝ => (1 : ℝ) / (u ^ 2 + 2))
  rw [sub_inv_image_Ioi, setIntegral_univ] at hsub
  have heq : (∫ y in Set.Ioi (0 : ℝ), |1 + 1 / y ^ 2| • ((1 : ℝ) / ((y - y⁻¹) ^ 2 + 2))) =
      ∫ y in Set.Ioi (0 : ℝ), (1 + y ^ 2) / (1 + y ^ 4) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have hy0 : y ≠ 0 := hy.ne'
    have hy_pos : 0 < y := hy
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    have h1 : (1 + y ^ 4 : ℝ) ≠ 0 := by positivity
    field_simp [hy0, h1]
    ring
  rw [← heq, ← hsub, integral_inv_sq_add_two]

private lemma integrableOn_one_add_sq_div_one_add_pow_four :
    IntegrableOn (fun y : ℝ => (1 + y ^ 2) / (1 + y ^ 4)) (Set.Ioi (0 : ℝ)) := by
  rcases sub_inv_deriv_and_inj with ⟨hf', hinj⟩
  have hint := integrable_inv_sq_add_two.integrableOn (s := Set.univ)
  rw [← sub_inv_image_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj] at hint
  refine hint.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy0 : y ≠ 0 := hy.ne'
  have hy_pos : 0 < y := hy
  dsimp only
  rw [smul_eq_mul, abs_of_pos (by positivity)]
  have h1 : (1 + y ^ 4 : ℝ) ≠ 0 := by positivity
  field_simp [hy0, h1]
  ring

private lemma integrableOn_Ioi_of_le_rational {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ y ∈ Set.Ioi (0 : ℝ), ‖g y‖ ≤ (1 + y ^ 2) / (1 + y ^ 4)) :
    IntegrableOn g (Set.Ioi (0 : ℝ)) :=
  integrableOn_one_add_sq_div_one_add_pow_four.mono' hg_cont.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_bd)

private lemma integrableOn_inv_one_add_pow_four :
    IntegrableOn (fun y : ℝ => (1 : ℝ) / (1 + y ^ 4)) (Set.Ioi (0 : ℝ)) := by
  refine integrableOn_Ioi_of_le_rational
    (Continuous.div continuous_const (by fun_prop) (fun y => by positivity)) (fun y _ => ?_)
  have hpos : 0 ≤ (1 + y ^ 4 : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg y]) hpos

private lemma integrableOn_sq_div_one_add_pow_four :
    IntegrableOn (fun y : ℝ => y ^ 2 / (1 + y ^ 4)) (Set.Ioi (0 : ℝ)) := by
  refine integrableOn_Ioi_of_le_rational
    (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)) (fun y _ => ?_)
  have hpos : 0 ≤ (1 + y ^ 4 : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith) hpos

/-- Evaluation of `∫ y in Set.Ioi 0, 1 / (1 + y ^ 4) = π / (2 * √2)`. -/
public theorem integral_inv_one_add_pow_four_problem3830 :
    ∫ y in Set.Ioi (0 : ℝ), (1 : ℝ) / (1 + y ^ 4) = Real.pi / (2 * Real.sqrt 2) := by
  have hsum : (fun y : ℝ => (1 + y ^ 2) / (1 + y ^ 4)) =
      fun y => (1 : ℝ) / (1 + y ^ 4) + y ^ 2 / (1 + y ^ 4) := by
    ext y
    ring
  have hadd := integral_add integrableOn_inv_one_add_pow_four integrableOn_sq_div_one_add_pow_four
  change ∫ y in Set.Ioi (0 : ℝ), (1 : ℝ) / (1 + y ^ 4) + y ^ 2 / (1 + y ^ 4) = _ at hadd
  rw [← hsum, integral_one_add_sq_div_one_add_pow_four_problem3830] at hadd
  rw [← integral_inv_one_add_pow_four_eq_problem3830] at hadd
  linarith [show Real.pi / Real.sqrt 2 = 2 * (Real.pi / (2 * Real.sqrt 2)) by ring]

/-- Evaluation of `∫ y in Set.Ioi 0, y ^ 2 / (1 + y ^ 4) = π / (2 * √2)`. -/
public theorem integral_sq_div_one_add_pow_four_problem3830 :
    ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (1 + y ^ 4) = Real.pi / (2 * Real.sqrt 2) := by
  rw [← integral_inv_one_add_pow_four_eq_problem3830]
  exact integral_inv_one_add_pow_four_problem3830

/-! ### Step 4: Finite-Strip Fubini on `(0, R) × (0, +∞)` & Exact IBP Primitives -/

private lemma integrable_exp_neg_strip {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun z : ℝ × ℝ => Real.exp (-z.1 * z.2 ^ 2))
      ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  refine (integrable_prod_iff
    (by fun_prop : Continuous fun z : ℝ × ℝ => Real.exp (-z.1 * z.2 ^ 2)).aestronglyMeasurable).mpr
    ⟨?_, ?_⟩
  · refine ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => ?_)
    exact (integrable_exp_neg_mul_sq hx.1).restrict
  · have hrpow : IntegrableOn (fun x : ℝ => (Real.sqrt Real.pi / 2) * x ^ (-(1 / 2 : ℝ)))
        (Set.Ioo (0 : ℝ) R) := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
      exact (hi.mono_set Set.Ioo_subset_Ioc_self).const_mul (Real.sqrt Real.pi / 2)
    refine hrpow.congr_fun (fun x hx => ?_) measurableSet_Ioo
    have hnorm : (∫ y in Set.Ioi (0 : ℝ), ‖Real.exp (-x * y ^ 2)‖) =
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-x * y ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      exact Real.norm_of_nonneg (Real.exp_pos _).le
    rw [hnorm, integral_gaussian_Ioi x, Real.sqrt_div Real.pi_pos.le x]
    have hx_pos : 0 < x := hx.1
    dsimp only
    rw [Real.rpow_neg hx_pos.le, ← Real.sqrt_eq_rpow]
    ring

private lemma half_integral_div_sqrt_eq_fubini {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∀ x, |φ x| ≤ 1) {R : ℝ} (hR : 0 ≤ R) :
    (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, φ x / Real.sqrt x =
      (1 / Real.sqrt Real.pi) *
        ∫ y in Set.Ioi (0 : ℝ), ∫ x in (0 : ℝ)..R, Real.exp (-x * y ^ 2) * φ x := by
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) R)
  let ν₀ := volume.restrict (Set.Ioi (0 : ℝ))
  have hint_prod :
      Integrable (fun z : ℝ × ℝ => φ z.1 * Real.exp (-z.1 * z.2 ^ 2)) (μ₀.prod ν₀) := by
    have hcont : Continuous fun z : ℝ × ℝ => φ z.1 * Real.exp (-z.1 * z.2 ^ 2) :=
      (hφ_cont.comp continuous_fst).mul (by fun_prop)
    refine (integrable_exp_neg_strip hR).mono' hcont.aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |φ z.1| * Real.exp (-z.1 * z.2 ^ 2) ≤ 1 * Real.exp (-z.1 * z.2 ^ 2) :=
        mul_le_mul_of_nonneg_right (hφ_bd z.1) (Real.exp_pos _).le
      _ = Real.exp (-z.1 * z.2 ^ 2) := one_mul _
  have hfub :
      (∫ x in Set.Ioo (0 : ℝ) R, ∫ y in Set.Ioi (0 : ℝ), φ x * Real.exp (-x * y ^ 2)) =
        ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioo (0 : ℝ) R, φ x * Real.exp (-x * y ^ 2) :=
    (MeasureTheory.integral_prod _ hint_prod).symm.trans
      (MeasureTheory.integral_prod_symm _ hint_prod)
  have hL : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, φ x / Real.sqrt x =
      (1 / Real.sqrt Real.pi) *
        ∫ x in Set.Ioo (0 : ℝ) R, ∫ y in Set.Ioi (0 : ℝ), φ x * Real.exp (-x * y ^ 2) := by
    rw [intervalIntegral.integral_of_le hR, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have hg := gaussian_inv_sqrt_problem3830 hx.1
    rw [MeasureTheory.integral_const_mul]
    calc
      1 / 2 * (φ x / Real.sqrt x) = 1 / 2 * φ x * (1 / Real.sqrt x) := by ring
      _ = 1 / Real.sqrt Real.pi * (φ x * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-x * y ^ 2)) := by
        rw [hg]
        ring
  have hR_eq : (∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioo (0 : ℝ) R, φ x * Real.exp (-x * y ^ 2)) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in (0 : ℝ)..R, Real.exp (-x * y ^ 2) * φ x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    rw [intervalIntegral.integral_of_le hR, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x _ => mul_comm _ _)
  rw [hL, hfub, hR_eq]

/-- Exact finite-`R` IBP evaluation for `∫ x in 0..R, exp (-x * y²) * sin x`. -/
public theorem integral_exp_mul_sin_problem3830 (y R : ℝ) :
    ∫ x in (0 : ℝ)..R, Real.exp (-x * y ^ 2) * Real.sin x =
      1 / (1 + y ^ 4) -
        Real.exp (-R * y ^ 2) * (y ^ 2 * Real.sin R + Real.cos R) / (1 + y ^ 4) := by
  let F : ℝ → ℝ := fun t =>
    -(Real.exp (-t * y ^ 2) * (y ^ 2 * Real.sin t + Real.cos t)) / (1 + y ^ 4)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (Real.exp (-x * y ^ 2) * Real.sin x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t * y ^ 2))
        (Real.exp (-x * y ^ 2) * (-y ^ 2)) x := by
      simpa [neg_mul] using ((hasDerivAt_id x).neg.mul_const (y ^ 2)).exp
    have h2 : HasDerivAt (fun t : ℝ => y ^ 2 * Real.sin t + Real.cos t)
        (y ^ 2 * Real.cos x - Real.sin x) x := by
      simpa [sub_eq_add_neg] using ((Real.hasDerivAt_sin x).const_mul (y ^ 2)).fun_add
        (Real.hasDerivAt_cos x)
    have hp : (1 + y ^ 4 : ℝ) ≠ 0 := by positivity
    exact ((h1.mul h2).neg.div_const (1 + y ^ 4)).congr_deriv (by
      field_simp [hp]
      ring)
  have hint :
      IntervalIntegrable (fun x : ℝ => Real.exp (-x * y ^ 2) * Real.sin x) volume 0 R :=
    (by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-x * y ^ 2) * Real.sin x).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  norm_num
  ring

/-- Exact finite-`R` IBP evaluation for `∫ x in 0..R, exp (-x * y²) * cos x`. -/
public theorem integral_exp_mul_cos_problem3830 (y R : ℝ) :
    ∫ x in (0 : ℝ)..R, Real.exp (-x * y ^ 2) * Real.cos x =
      y ^ 2 / (1 + y ^ 4) +
        Real.exp (-R * y ^ 2) * (Real.sin R - y ^ 2 * Real.cos R) / (1 + y ^ 4) := by
  let F : ℝ → ℝ := fun t =>
    Real.exp (-t * y ^ 2) * (Real.sin t - y ^ 2 * Real.cos t) / (1 + y ^ 4)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (Real.exp (-x * y ^ 2) * Real.cos x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t * y ^ 2))
        (Real.exp (-x * y ^ 2) * (-y ^ 2)) x := by
      simpa [neg_mul] using ((hasDerivAt_id x).neg.mul_const (y ^ 2)).exp
    have h2 : HasDerivAt (fun t : ℝ => Real.sin t - y ^ 2 * Real.cos t)
        (Real.cos x - y ^ 2 * (-Real.sin x)) x :=
      (Real.hasDerivAt_sin x).fun_sub ((Real.hasDerivAt_cos x).const_mul (y ^ 2))
    have hp : (1 + y ^ 4 : ℝ) ≠ 0 := by positivity
    exact ((h1.mul h2).div_const (1 + y ^ 4)).congr_deriv (by
      field_simp [hp]
      ring)
  have hint :
      IntervalIntegrable (fun x : ℝ => Real.exp (-x * y ^ 2) * Real.cos x) volume 0 R :=
    (by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-x * y ^ 2) * Real.cos x).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  norm_num
  ring

/-- Algebraic equivalence `Real.sqrt (Real.pi / 8) = Real.sqrt (2 * Real.pi) / 4`. -/
public theorem sqrt_pi_div_eight_eq_problem3830 :
    Real.sqrt (Real.pi / 8) = Real.sqrt (2 * Real.pi) / 4 := by
  have h : Real.pi / 8 = (2 * Real.pi) / 4 ^ 2 := by ring
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]

private lemma inv_sqrt_pi_mul_rational_val :
    (1 / Real.sqrt Real.pi) * (Real.pi / (2 * Real.sqrt 2)) = Real.sqrt (Real.pi / 8) := by
  have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  have h8 : (2 * Real.sqrt 2) = Real.sqrt 8 := by
    calc
      2 * Real.sqrt 2 = Real.sqrt (2 ^ 2) * Real.sqrt 2 := by rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * 2) := (Real.sqrt_mul (by norm_num) 2).symm
      _ = Real.sqrt 8 := by norm_num
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_div Real.pi_pos.le 8, ← h8]
  calc
    (1 / Real.sqrt Real.pi) * (Real.pi / (2 * Real.sqrt 2)) =
        (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt Real.pi / (2 * Real.sqrt 2)) := by
          nth_rw 2 [hpi]
    _ = Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
          field_simp [hpi0]

private lemma abs_sq_mul_sin_add_cos_le (R y : ℝ) :
    |y ^ 2 * Real.sin R + Real.cos R| ≤ 1 + y ^ 2 := by
  calc
    |y ^ 2 * Real.sin R + Real.cos R| ≤ |y ^ 2 * Real.sin R| + |Real.cos R| := abs_add_le _ _
    _ = y ^ 2 * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    _ ≤ y ^ 2 * 1 + 1 := add_le_add
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one R) (sq_nonneg y)) (Real.abs_cos_le_one R)
    _ = 1 + y ^ 2 := by ring

private lemma abs_sin_sub_sq_mul_cos_le (R y : ℝ) :
    |Real.sin R - y ^ 2 * Real.cos R| ≤ 1 + y ^ 2 := by
  calc
    |Real.sin R - y ^ 2 * Real.cos R| ≤ |Real.sin R| + |y ^ 2 * Real.cos R| := abs_sub _ _
    _ = |Real.sin R| + y ^ 2 * |Real.cos R| := by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    _ ≤ 1 + y ^ 2 * 1 := add_le_add (Real.abs_sin_le_one R)
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one R) (sq_nonneg y))
    _ = 1 + y ^ 2 := by ring

private lemma integrableOn_exp_rem {R : ℝ} (hR : 0 ≤ R) {num : ℝ → ℝ}
    (hnum_cont : Continuous num) (hnum_bd : ∀ y, |num y| ≤ 1 + y ^ 2) :
    IntegrableOn (fun y : ℝ => Real.exp (-R * y ^ 2) * num y / (1 + y ^ 4))
      (Set.Ioi (0 : ℝ)) := by
  have hc : Continuous fun y : ℝ => Real.exp (-R * y ^ 2) * num y / (1 + y ^ 4) :=
    ((by fun_prop : Continuous fun y : ℝ => Real.exp (-R * y ^ 2)).mul hnum_cont).div
      (by fun_prop) (fun y => by positivity)
  refine integrableOn_Ioi_of_le_rational hc (fun y _ => ?_)
  have hp : 0 < (1 + y ^ 4 : ℝ) := by positivity
  have hexp_le : Real.exp (-R * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  calc
    Real.exp (-R * y ^ 2) * |num y| ≤ 1 * (1 + y ^ 2) :=
      mul_le_mul hexp_le (hnum_bd y) (abs_nonneg _) (by positivity)
    _ = 1 + y ^ 2 := one_mul _

/-- Finite-`R` representation for `(1 / 2) * ∫ x in 0..R, sin x / √x` (`R ≥ 0`). -/
public theorem integral_sin_div_sqrt_eq_sub_problem3830 {R : ℝ} (hR : 0 ≤ R) :
    (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, Real.sin x / Real.sqrt x =
      Real.sqrt (Real.pi / 8) -
        (1 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-R * y ^ 2) * (y ^ 2 * Real.sin R + Real.cos R) / (1 + y ^ 4) := by
  rw [half_integral_div_sqrt_eq_fubini Real.continuous_sin Real.abs_sin_le_one hR]
  have hinner :
      (∫ y in Set.Ioi (0 : ℝ), ∫ x in (0 : ℝ)..R, Real.exp (-x * y ^ 2) * Real.sin x) =
        ∫ y in Set.Ioi (0 : ℝ), (1 / (1 + y ^ 4) -
          Real.exp (-R * y ^ 2) * (y ^ 2 * Real.sin R + Real.cos R) / (1 + y ^ 4)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => integral_exp_mul_sin_problem3830 y R)
  have hrem_int : IntegrableOn (fun y : ℝ =>
      Real.exp (-R * y ^ 2) * (y ^ 2 * Real.sin R + Real.cos R) / (1 + y ^ 4))
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_rem hR (by fun_prop) (abs_sq_mul_sin_add_cos_le R)
  rw [hinner, integral_sub integrableOn_inv_one_add_pow_four hrem_int,
    integral_inv_one_add_pow_four_problem3830, mul_sub, inv_sqrt_pi_mul_rational_val]

/-- Finite-`R` representation for `(1 / 2) * ∫ x in 0..R, cos x / √x` (`R ≥ 0`). -/
public theorem integral_cos_div_sqrt_eq_add_problem3830 {R : ℝ} (hR : 0 ≤ R) :
    (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, Real.cos x / Real.sqrt x =
      Real.sqrt (Real.pi / 8) +
        (1 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-R * y ^ 2) * (Real.sin R - y ^ 2 * Real.cos R) / (1 + y ^ 4) := by
  rw [half_integral_div_sqrt_eq_fubini Real.continuous_cos Real.abs_cos_le_one hR]
  have hinner :
      (∫ y in Set.Ioi (0 : ℝ), ∫ x in (0 : ℝ)..R, Real.exp (-x * y ^ 2) * Real.cos x) =
        ∫ y in Set.Ioi (0 : ℝ), (y ^ 2 / (1 + y ^ 4) +
          Real.exp (-R * y ^ 2) * (Real.sin R - y ^ 2 * Real.cos R) / (1 + y ^ 4)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => integral_exp_mul_cos_problem3830 y R)
  have hrem_int : IntegrableOn (fun y : ℝ =>
      Real.exp (-R * y ^ 2) * (Real.sin R - y ^ 2 * Real.cos R) / (1 + y ^ 4))
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_rem hR (by fun_prop) (abs_sin_sub_sq_mul_cos_le R)
  rw [hinner, integral_add integrableOn_sq_div_one_add_pow_four hrem_int,
    integral_sq_div_one_add_pow_four_problem3830, mul_add, inv_sqrt_pi_mul_rational_val]

/-! ### Step 5: Dominated Convergence Limits & Fresnel Corollaries -/

private lemma tendsto_rem_integral_zero (num : ℝ → ℝ → ℝ)
    (hnum_cont : ∀ R, Continuous (num R)) (hnum_bd : ∀ R y, |num R y| ≤ 1 + y ^ 2) :
    Tendsto (fun R : ℝ => ∫ y in Set.Ioi (0 : ℝ),
      Real.exp (-R * y ^ 2) * num R y / (1 + y ^ 4)) atTop (nhds 0) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun R y => Real.exp (-R * y ^ 2) * num R y / (1 + y ^ 4)
  let bound : ℝ → ℝ := fun y => (1 + y ^ 2) / (1 + y ^ 4)
  have hmeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) μ := by
    refine eventually_atTop.mpr ⟨0, fun R _ => ?_⟩
    have hc : Continuous (F R) := by
      have h1 : Continuous (fun y : ℝ => Real.exp (-R * y ^ 2) * num R y) :=
        (by fun_prop : Continuous fun y : ℝ => Real.exp (-R * y ^ 2)).mul (hnum_cont R)
      exact h1.div (by fun_prop) (fun y => by positivity)
    exact hc.aestronglyMeasurable
  have hbd : ∀ᶠ R : ℝ in atTop, ∀ᵐ y ∂μ, ‖F R y‖ ≤ bound y := by
    refine eventually_atTop.mpr ⟨0, fun R hR => ae_of_all _ (fun y => ?_)⟩
    have hp : 0 < (1 + y ^ 4 : ℝ) := by positivity
    have hexp_le : Real.exp (-R * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    dsimp [F, bound]
    simp only [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hp]
    refine div_le_div_of_nonneg_right ?_ hp.le
    calc
      Real.exp (-R * y ^ 2) * |num R y| ≤ 1 * (1 + y ^ 2) :=
        mul_le_mul hexp_le (hnum_bd R y) (abs_nonneg _) (by positivity)
      _ = 1 + y ^ 2 := one_mul _
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun R : ℝ => F R y) atTop (nhds 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy_sq : 0 < y ^ 2 := sq_pos_of_pos hy
    have hexp0 : Tendsto (fun R : ℝ => Real.exp (-R * y ^ 2) * bound y) atTop (nhds 0) := by
      have he : Tendsto (fun R : ℝ => Real.exp (-(R * y ^ 2))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hy_sq))
      simpa only [neg_mul, zero_mul] using he.mul_const (bound y)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hexp0)
    intro R
    have hp : 0 < (1 + y ^ 4 : ℝ) := by positivity
    dsimp [F, bound]
    simp only [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hp]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnum_bd R y) (Real.exp_pos _).le) hp.le
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hmeas hbd
    integrableOn_one_add_sq_div_one_add_pow_four hlim
  rw [integral_zero] at hdct
  exact hdct

/-- Improper sine Dirichlet-Fresnel limit (`R → +∞`):
`Tendsto (fun R : ℝ => (1 / 2) * ∫ x in (0 : ℝ)..R, Real.sin x / √x) atTop (nhds √(π / 8))`. -/
public theorem tendsto_half_integral_sin_div_sqrt_problem3830 :
    Tendsto (fun R : ℝ => (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, Real.sin x / Real.sqrt x)
      atTop (nhds (Real.sqrt (Real.pi / 8))) := by
  have h0 : Tendsto (fun R : ℝ => ∫ y in Set.Ioi (0 : ℝ),
      Real.exp (-R * y ^ 2) * (y ^ 2 * Real.sin R + Real.cos R) / (1 + y ^ 4))
      atTop (nhds 0) :=
    tendsto_rem_integral_zero (fun R y => y ^ 2 * Real.sin R + Real.cos R)
      (fun _ => by fun_prop) abs_sq_mul_sin_add_cos_le
  have hlim : Tendsto (fun R : ℝ => Real.sqrt (Real.pi / 8) -
      (1 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-R * y ^ 2) * (y ^ 2 * Real.sin R + Real.cos R) / (1 + y ^ 4))
      atTop (nhds (Real.sqrt (Real.pi / 8))) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
  refine hlim.congr' (eventually_atTop.mpr ⟨0, fun R hR => ?_⟩)
  exact (integral_sin_div_sqrt_eq_sub_problem3830 hR).symm

/-- Improper cosine Dirichlet-Fresnel limit (`R → +∞`):
`Tendsto (fun R : ℝ => (1 / 2) * ∫ x in (0 : ℝ)..R, Real.cos x / √x) atTop (nhds √(π / 8))`. -/
public theorem tendsto_half_integral_cos_div_sqrt_problem3830 :
    Tendsto (fun R : ℝ => (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..R, Real.cos x / Real.sqrt x)
      atTop (nhds (Real.sqrt (Real.pi / 8))) := by
  have h0 : Tendsto (fun R : ℝ => ∫ y in Set.Ioi (0 : ℝ),
      Real.exp (-R * y ^ 2) * (Real.sin R - y ^ 2 * Real.cos R) / (1 + y ^ 4))
      atTop (nhds 0) :=
    tendsto_rem_integral_zero (fun R y => Real.sin R - y ^ 2 * Real.cos R)
      (fun _ => by fun_prop) abs_sin_sub_sq_mul_cos_le
  have hlim : Tendsto (fun R : ℝ => Real.sqrt (Real.pi / 8) +
      (1 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-R * y ^ 2) * (Real.sin R - y ^ 2 * Real.cos R) / (1 + y ^ 4))
      atTop (nhds (Real.sqrt (Real.pi / 8))) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  refine hlim.congr' (eventually_atTop.mpr ⟨0, fun R hR => ?_⟩)
  exact (integral_cos_div_sqrt_eq_add_problem3830 hR).symm

/-- Fresnel sine integral (`T → +∞`):
`Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..T, Real.sin (x ^ 2)) atTop (nhds √(π / 8))`. -/
public theorem tendsto_fresnel_sin_problem3830 :
    Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..T, Real.sin (x ^ 2))
      atTop (nhds (Real.sqrt (Real.pi / 8))) := by
  have hsq : Tendsto (fun T : ℝ => T ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  refine (tendsto_half_integral_sin_div_sqrt_problem3830.comp hsq).congr'
    (eventually_atTop.mpr ⟨0, fun T hT => ?_⟩)
  exact (integral_sin_sq_eq_half_problem3830 hT).symm

/-- Fresnel cosine integral (`T → +∞`):
`Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..T, Real.cos (x ^ 2)) atTop (nhds √(π / 8))`. -/
public theorem tendsto_fresnel_cos_problem3830 :
    Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..T, Real.cos (x ^ 2))
      atTop (nhds (Real.sqrt (Real.pi / 8))) := by
  have hsq : Tendsto (fun T : ℝ => T ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  refine (tendsto_half_integral_cos_div_sqrt_problem3830.comp hsq).congr'
    (eventually_atTop.mpr ⟨0, fun T hT => ?_⟩)
  exact (integral_cos_sq_eq_half_problem3830 hT).symm

/-- Sequential Fresnel sine limit (`n : ℕ → ∞`), connecting directly to `Problem4167`. -/
public theorem tendsto_nat_fresnel_sin_problem3830 :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(n : ℝ), Real.sin (x ^ 2))
      atTop (nhds (Real.sqrt (Real.pi / 8))) :=
  tendsto_fresnel_sin_problem3830.comp tendsto_natCast_atTop_atTop

/-- Sequential Fresnel cosine limit (`n : ℕ → ∞`), connecting directly to `Problem4167`. -/
public theorem tendsto_nat_fresnel_cos_problem3830 :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(n : ℝ), Real.cos (x ^ 2))
      atTop (nhds (Real.sqrt (Real.pi / 8))) :=
  tendsto_fresnel_cos_problem3830.comp tendsto_natCast_atTop_atTop

/-- Corollary connecting directly to `Problem4167`:
`(∫ x in 0..n, sin (x²)) * (∫ y in 0..n, cos (y²)) → π / 8`. -/
public theorem tendsto_nat_fresnel_product_problem3830 :
    Tendsto (fun n : ℕ => (∫ x in (0 : ℝ)..(n : ℝ), Real.sin (x ^ 2)) *
        ∫ y in (0 : ℝ)..(n : ℝ), Real.cos (y ^ 2))
      atTop (nhds (Real.pi / 8)) := by
  have hmul := tendsto_nat_fresnel_sin_problem3830.mul tendsto_nat_fresnel_cos_problem3830
  simpa only [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 8)] using hmul

end Problem3830
