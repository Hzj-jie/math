/-
Problem: Demidovich Problem 4168 (PDF p. 315 / book p. 303 — Improper Double Integrals, §9)
Prove that although both iterated integrals
  ∫₁⁺∞ dx ∫₁⁺∞ (x² - y²) / (x² + y²)² dy   and   ∫₁⁺∞ dy ∫₁⁺∞ (x² - y²) / (x² + y²)² dx
converge (to -π / 4 and π / 4, respectively), the improper double integral
  ∬_{x ≥ 1, y ≥ 1} (x² - y²) / (x² + y²)² dx dy
diverges.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4168 — Convergent Iterated Integrals vs. Divergent Double Integral

Formalization of Demidovich Problem 4168 over `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`:
1. **Domain & integrand**: `domain4168 = {(x, y) | 1 ≤ x ∧ 1 ≤ y}` and
   `integrand4168 (x, y) = (x² - y²) / (x² + y²)²`.
2. **Exact inner antiderivative & finite-rectangle formula (`1 ≤ A`, `1 ≤ B`)**:
   - `∫ y in (1 : ℝ)..B, integrand4168 (x, y) = B / (x² + B²) - 1 / (x² + 1)` (`x ≠ 0`).
   - `∬_{[1, A] × [1, B]} integrand4168 = arctan(A / B) - arctan(1 / B) - arctan A + π / 4`.
3. **Both iterated integrals converge**:
   - `∫ x in Ici 1, ∫ y in Ici 1, integrand4168 (x, y) = -π / 4` (with `IntegrableOn` and
     `Tendsto`).
   - `∫ y in Ici 1, ∫ x in Ici 1, integrand4168 (x, y) = π / 4` (by `x ↔ y` sign flip).
4. **Growing-rectangle compact exhaustions (`[1, k B] × [1, B]`, `k > 0`)**:
   - `rectExhaust4168 k n = [1, max 1 (k n)] × [1, max 1 n]` is a monotone compact exhaustion of
     `domain4168` whose integrals converge to `arctan k - π / 4`.
   - Concrete differing limits: `k = 1 → 0` (identically `0`), `k = √3 → π / 12`,
     `[1, n²] × [1, n] → π / 4`, and `[1, n] × [1, n²] → -π / 4`.
5. **Divergence of the double integral**:
   - `¬ IntegrableOn integrand4168 domain4168` (via conflicting exhaustion limits + DCT).
   - Positive region `posRegion4168 = {(x, y) | 1 ≤ y ≤ x}`: truncating at `x ≤ A` yields
     `(1 / 2) log A - (arctan A - π / 4) → +∞`, proving `¬ IntegrableOn` on `posRegion4168` and
     `¬ IntegrableOn (fun p => |integrand4168 p|) domain4168`.
6. **`EuclideanSpace ℝ (Fin 2)` equivalents**: exhaustion limits and non-integrability.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter intervalIntegral
open scoped Real

/-- Domain `domain4168 = {(x, y) | 1 ≤ x ∧ 1 ≤ y}`. -/
public abbrev domain4168 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2}

/-- Integrand `integrand4168 (x, y) = (x² - y²) / (x² + y²)²`. -/
public noncomputable abbrev integrand4168 (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2

/-- Growing-rectangle compact exhaustion `rectExhaust4168 k n = [1, max 1 (k n)] × [1, max 1 n]`. -/
public abbrev rectExhaust4168 (k : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (1 : ℝ) (max 1 (k * n)) ×ˢ Set.Icc (1 : ℝ) (max 1 n)

/-- Positive-sign region `posRegion4168 = {(x, y) | 1 ≤ y ∧ y ≤ x}`. -/
public abbrev posRegion4168 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ p.2 ∧ p.2 ≤ p.1}

namespace Problem4168

private lemma domain4168_eq_prod :
    domain4168 = Set.Ici (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) := by
  ext ⟨x, y⟩
  simp only [domain4168, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]

private lemma integrand4168_swap (x y : ℝ) :
    integrand4168 (x, y) = -integrand4168 (y, x) := by
  simp only [integrand4168]
  ring

private lemma hasDerivAt_div_sum_sq (x y : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (x ^ 2 + t ^ 2)) (integrand4168 (x, y)) y := by
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hd_den : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
    exact ((hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)).congr_deriv (by norm_num)
  exact ((hasDerivAt_id y).fun_div hd_den hden).congr_deriv (by
    simp only [integrand4168, id_eq]
    field_simp [hden]
    ring)

private lemma hasDerivAt_arctan_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
  have hden : x ^ 2 + c ^ 2 ≠ 0 := by positivity
  have hd := (Real.hasDerivAt_arctan (x / c)).comp x ((hasDerivAt_id x).div_const c)
  exact hd.congr_deriv (by
    field_simp [hc, hden]
    ring)

private lemma continuous_integrand_slice {x : ℝ} (hx : x ≠ 0) :
    Continuous fun y : ℝ => integrand4168 (x, y) :=
  Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)

private lemma continuousOn_integrand_domain :
    ContinuousOn integrand4168 domain4168 := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => ?_)
  have hx : 1 ≤ p.1 := hp.1
  have hy : 1 ≤ p.2 := hp.2
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith
  exact pow_ne_zero 2 hpos.ne'

private lemma integral_c_div_sq_add_sq {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∫ x in (1 : ℝ)..A, c / (x ^ 2 + c ^ 2) = Real.arctan (A / c) - Real.arctan (1 / c) := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) A,
      HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x :=
    fun x _ => hasDerivAt_arctan_div hc.ne' x
  have hc_cont : Continuous fun x : ℝ => c / (x ^ 2 + c ^ 2) :=
    Continuous.div continuous_const (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_cont.intervalIntegrable 1 A)

private lemma integrableOn_Ici_of_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi (1 : ℝ))) :
    IntegrableOn f (Set.Ici (1 : ℝ)) := by
  have hset : Set.Ici (1 : ℝ) = ({1} : Set ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi, le_iff_eq_or_lt]
    exact ⟨fun h => h.elim (fun he => Or.inl he.symm) Or.inr,
      fun h => h.elim (fun he => Or.inl he.symm) Or.inr⟩
  rw [hset]
  exact IntegrableOn.union (integrableOn_singleton (hx := by simp)) hf

private lemma integrableOn_inv_sq_add_sq {x : ℝ} (hx : x ≠ 0) :
    IntegrableOn (fun y : ℝ => 1 / (x ^ 2 + y ^ 2)) (Set.Ioi (1 : ℝ)) := by
  have hax : 0 < |x| := abs_pos.mpr hx
  let g : ℝ → ℝ := fun y => (1 / |x|) * Real.arctan (y / |x|)
  have hg' : ∀ y ∈ Set.Ioi (1 : ℝ), HasDerivAt g (1 / (x ^ 2 + y ^ 2)) y := by
    intro y _
    have h := (hasDerivAt_arctan_div hax.ne' y).const_mul (1 / |x|)
    refine h.congr_deriv ?_
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hax.ne', hden]
    rw [hsq]
    ring
  have hg_cont : ContinuousWithinAt g (Set.Ici (1 : ℝ)) 1 :=
    (by fun_prop : Continuous g).continuousWithinAt
  have hg_lim : Tendsto g atTop (nhds ((1 / |x|) * (Real.pi / 2))) := by
    have hdiv : Tendsto (fun y : ℝ => y / |x|) atTop atTop :=
      tendsto_id.atTop_div_const hax
    have hatan : Tendsto (fun y : ℝ => Real.arctan (y / |x|)) atTop (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
    exact tendsto_const_nhds.mul hatan
  exact integrableOn_Ioi_deriv_of_nonneg hg_cont hg' (fun y _ => by positivity) hg_lim

private lemma tendsto_div_sum_sq_atTop (x : ℝ) :
    Tendsto (fun y : ℝ => y / (x ^ 2 + y ^ 2)) atTop (nhds 0) := by
  have hinv : Tendsto (fun y : ℝ => (1 : ℝ) / y) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun y hy => by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun y hy => ?_⟩) hinv
  have hy_pos : 0 < y := by linarith
  rw [div_le_div_iff₀ (by positivity) hy_pos]
  nlinarith [sq_nonneg x]

private lemma integrableOn_Ici_inv_one_add_sq :
    IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + 1)) (Set.Ici (1 : ℝ)) := by
  have h := integrableOn_inv_sq_add_sq (x := 1) one_ne_zero
  have heq : (fun y : ℝ => 1 / (1 ^ 2 + y ^ 2)) = fun x : ℝ => 1 / (x ^ 2 + 1) := by
    ext x
    ring
  rw [heq] at h
  exact integrableOn_Ici_of_Ioi h

private lemma integral_Ici_inv_one_add_sq :
    ∫ x in Set.Ici (1 : ℝ), 1 / (x ^ 2 + 1) = Real.pi / 4 := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hIoi : IntegrableOn (fun x : ℝ => 1 / (x ^ 2 + 1)) (Set.Ioi (1 : ℝ)) := by
    have h := integrableOn_inv_sq_add_sq (x := 1) one_ne_zero
    convert h using 1
    ext x
    ring
  have hd : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt Real.arctan (1 / (x ^ 2 + 1)) x := by
    intro x _
    exact (Real.hasDerivAt_arctan x).congr_deriv (by ring)
  have hlim : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hIoi hlim, Real.arctan_one]
  ring

private lemma abs_integrand_le_inv_sq_add_sq (x y : ℝ) :
    |integrand4168 (x, y)| ≤ 1 / (x ^ 2 + y ^ 2) := by
  simp only [integrand4168]
  by_cases h : x ^ 2 + y ^ 2 = 0
  · simp [h]
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [abs_div, abs_of_pos (pow_pos hpos 2)]
    have hnum : |x ^ 2 - y ^ 2| ≤ x ^ 2 + y ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y]⟩
    calc
      |x ^ 2 - y ^ 2| / (x ^ 2 + y ^ 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum (pow_pos hpos 2).le
      _ = 1 / (x ^ 2 + y ^ 2) := by field_simp [hpos.ne']

private lemma integral_rect_eq_iterated {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∫ p in Set.Icc (1 : ℝ) A ×ˢ Set.Icc (1 : ℝ) B, integrand4168 p =
      ∫ x in (1 : ℝ)..A, ∫ y in (1 : ℝ)..B, integrand4168 (x, y) := by
  have hsub : Set.Icc (1 : ℝ) A ×ˢ Set.Icc (1 : ℝ) B ⊆ domain4168 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨hx.1, hy.1⟩
  have hint : IntegrableOn integrand4168 (Set.Icc (1 : ℝ) A ×ˢ Set.Icc (1 : ℝ) B) :=
    (continuousOn_integrand_domain.mono hsub).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.setIntegral_prod integrand4168 hint]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB]

end Problem4168

/-! ### Step 1: Inner 1D Integral & Exact Finite-Rectangle Formula -/

/-- Exact inner `y`-integral (`x ≠ 0`):
`∫ y in (1 : ℝ)..B, integrand4168 (x, y) = B / (x² + B²) - 1 / (x² + 1)`. -/
public theorem inner_integral_y_problem4168 {x : ℝ} (hx : x ≠ 0) (B : ℝ) :
    ∫ y in (1 : ℝ)..B, integrand4168 (x, y) = B / (x ^ 2 + B ^ 2) - 1 / (x ^ 2 + 1) := by
  have hderiv : ∀ y ∈ Set.uIcc (1 : ℝ) B,
      HasDerivAt (fun t : ℝ => t / (x ^ 2 + t ^ 2)) (integrand4168 (x, y)) y :=
    fun y _ => Problem4168.hasDerivAt_div_sum_sq x y hx
  have hint : IntervalIntegrable (fun y : ℝ => integrand4168 (x, y)) volume 1 B :=
    (Problem4168.continuous_integrand_slice hx).intervalIntegrable 1 B
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Exact finite-rectangle integral (`1 ≤ A`, `1 ≤ B`):
`∬_{[1, A] × [1, B]} integrand4168 = arctan(A / B) - arctan(1 / B) - arctan A + π / 4`. -/
public theorem integral_rect_problem4168 {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∫ p in Set.Icc (1 : ℝ) A ×ˢ Set.Icc (1 : ℝ) B, integrand4168 p =
      Real.arctan (A / B) - Real.arctan (1 / B) - Real.arctan A + Real.pi / 4 := by
  have hB_pos : 0 < B := by linarith
  rw [Problem4168.integral_rect_eq_iterated hA hB]
  have hcongr : ∫ x in (1 : ℝ)..A, ∫ y in (1 : ℝ)..B, integrand4168 (x, y) =
      ∫ x in (1 : ℝ)..A, (B / (x ^ 2 + B ^ 2) - 1 / (x ^ 2 + 1)) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    have hx_mem : x ∈ Set.Icc (1 : ℝ) A := by rwa [Set.uIcc_of_le hA] at hx
    exact inner_integral_y_problem4168 (by linarith [hx_mem.1]) B
  have hcB : IntervalIntegrable (fun x : ℝ => B / (x ^ 2 + B ^ 2)) volume 1 A :=
    (Continuous.div continuous_const (by fun_prop) (fun x => by positivity)).intervalIntegrable 1 A
  have hc1 : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / (x ^ 2 + 1)) volume 1 A :=
    (Continuous.div continuous_const (by fun_prop) (fun x => by positivity)).intervalIntegrable 1 A
  rw [hcongr, intervalIntegral.integral_sub hcB hc1]
  have h1 := Problem4168.integral_c_div_sq_add_sq hB_pos A
  have h2 := Problem4168.integral_c_div_sq_add_sq (c := 1) one_pos A
  simp only [show ∀ x : ℝ, x ^ 2 + 1 ^ 2 = x ^ 2 + 1 by intro x; ring, div_one,
    Real.arctan_one] at h2
  rw [h1, h2]
  ring

/-! ### Step 2: Convergence of Both Iterated Integrals -/

/-- Lebesgue integrability of the inner `y`-slice on `Set.Ici 1` (`x ≠ 0`). -/
public theorem integrableOn_inner_y_problem4168 {x : ℝ} (hx : x ≠ 0) :
    IntegrableOn (fun y : ℝ => integrand4168 (x, y)) (Set.Ici (1 : ℝ)) := by
  refine Problem4168.integrableOn_Ici_of_Ioi ?_
  refine (Problem4168.integrableOn_inv_sq_add_sq hx).mono'
    (Problem4168.continuous_integrand_slice hx).aestronglyMeasurable ?_
  exact ae_of_all _ (fun y => by
    rw [Real.norm_eq_abs]
    exact Problem4168.abs_integrand_le_inv_sq_add_sq x y)

/-- Lebesgue inner `y`-integral on `Set.Ici 1` (`x ≠ 0`):
`∫ y in Set.Ici 1, integrand4168 (x, y) = -(1 / (x² + 1))`. -/
public theorem inner_integral_y_Ici_problem4168 {x : ℝ} (hx : x ≠ 0) :
    ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y) = -(1 / (x ^ 2 + 1)) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hIoi : IntegrableOn (fun y : ℝ => integrand4168 (x, y)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_inner_y_problem4168 hx).mono_set Set.Ioi_subset_Ici_self
  have hd : ∀ y ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => t / (x ^ 2 + t ^ 2)) (integrand4168 (x, y)) y :=
    fun y _ => Problem4168.hasDerivAt_div_sum_sq x y hx
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hIoi
    (Problem4168.tendsto_div_sum_sq_atTop x)]
  norm_num

/-- Improper inner `y`-integral limit (`B → +∞`, `x ≠ 0`). -/
public theorem tendsto_inner_integral_y_problem4168 {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun B : ℝ => ∫ y in (1 : ℝ)..B, integrand4168 (x, y))
      atTop (nhds (-(1 / (x ^ 2 + 1)))) := by
  have heq : (fun B : ℝ => ∫ y in (1 : ℝ)..B, integrand4168 (x, y)) =
      fun B => B / (x ^ 2 + B ^ 2) - 1 / (x ^ 2 + 1) := by
    ext B
    exact inner_integral_y_problem4168 hx B
  rw [heq]
  simpa only [zero_sub] using (Problem4168.tendsto_div_sum_sq_atTop x).sub tendsto_const_nhds

/-- Lebesgue integrability of the outer `x`-integral of the first iterated integral. -/
public theorem integrableOn_iterated_xy_problem4168 :
    IntegrableOn (fun x : ℝ => ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y))
      (Set.Ici (1 : ℝ)) := by
  refine Problem4168.integrableOn_Ici_inv_one_add_sq.neg.congr_fun (fun x hx => ?_)
    measurableSet_Ici
  exact (inner_integral_y_Ici_problem4168 (by linarith [hx.out])).symm

/-- First iterated integral (`dx dy`):
`∫ x in Set.Ici 1, ∫ y in Set.Ici 1, integrand4168 (x, y) = -(Real.pi / 4)`. -/
public theorem iterated_integral_xy_problem4168 :
    ∫ x in Set.Ici (1 : ℝ), ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y) =
      -(Real.pi / 4) := by
  have hcongr :
      (∫ x in Set.Ici (1 : ℝ), ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y)) =
        ∫ x in Set.Ici (1 : ℝ), -(1 / (x ^ 2 + 1)) :=
    setIntegral_congr_fun measurableSet_Ici (fun x hx =>
      inner_integral_y_Ici_problem4168 (by linarith [hx.out]))
  rw [hcongr, MeasureTheory.integral_neg, Problem4168.integral_Ici_inv_one_add_sq]

/-- Improper limit form of the first iterated integral (`A → +∞`). -/
public theorem tendsto_iterated_xy_problem4168 :
    Tendsto (fun A : ℝ => ∫ x in (1 : ℝ)..A, ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y))
      atTop (nhds (-(Real.pi / 4))) := by
  have heq : ∀ᶠ A : ℝ in atTop,
      (∫ x in (1 : ℝ)..A, ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y)) =
        -(Real.arctan A - Real.pi / 4) := by
    refine eventually_atTop.mpr ⟨1, fun A hA => ?_⟩
    have hc : (∫ x in (1 : ℝ)..A, ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y)) =
        ∫ x in (1 : ℝ)..A, -(1 / (x ^ 2 + 1)) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      have hxm : x ∈ Set.Icc (1 : ℝ) A := by rwa [Set.uIcc_of_le hA] at hx
      exact inner_integral_y_Ici_problem4168 (by linarith [hxm.1])
    rw [hc, intervalIntegral.integral_neg]
    have h2 := Problem4168.integral_c_div_sq_add_sq (c := 1) one_pos A
    simp only [show ∀ x : ℝ, x ^ 2 + 1 ^ 2 = x ^ 2 + 1 by intro x; ring, div_one,
      Real.arctan_one] at h2
    rw [h2]
  have hlim : Tendsto (fun A : ℝ => -(Real.arctan A - Real.pi / 4))
      atTop (nhds (-(Real.pi / 4))) := by
    have hatan : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hsub := (hatan.sub tendsto_const_nhds (b := Real.pi / 4)).neg
    simpa only [show -(Real.pi / 2 - Real.pi / 4) = -(Real.pi / 4) by ring] using hsub
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-- Lebesgue integrability of the inner `x`-slice on `Set.Ici 1` (`y ≠ 0`). -/
public theorem integrableOn_inner_x_problem4168 {y : ℝ} (hy : y ≠ 0) :
    IntegrableOn (fun x : ℝ => integrand4168 (x, y)) (Set.Ici (1 : ℝ)) := by
  have heq : (fun x : ℝ => integrand4168 (x, y)) = fun x => -integrand4168 (y, x) := by
    ext x
    exact Problem4168.integrand4168_swap x y
  rw [heq]
  exact (integrableOn_inner_y_problem4168 hy).neg

/-- Lebesgue inner `x`-integral on `Set.Ici 1` (`y ≠ 0`):
`∫ x in Set.Ici 1, integrand4168 (x, y) = 1 / (y² + 1)`. -/
public theorem inner_integral_x_Ici_problem4168 {y : ℝ} (hy : y ≠ 0) :
    ∫ x in Set.Ici (1 : ℝ), integrand4168 (x, y) = 1 / (y ^ 2 + 1) := by
  have heq : (fun x : ℝ => integrand4168 (x, y)) = fun x => -integrand4168 (y, x) := by
    ext x
    exact Problem4168.integrand4168_swap x y
  rw [heq, MeasureTheory.integral_neg, inner_integral_y_Ici_problem4168 hy, neg_neg]

/-- Improper inner `x`-integral limit (`A → +∞`, `y ≠ 0`). -/
public theorem tendsto_inner_integral_x_problem4168 {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun A : ℝ => ∫ x in (1 : ℝ)..A, integrand4168 (x, y))
      atTop (nhds (1 / (y ^ 2 + 1))) := by
  have heq : (fun A : ℝ => ∫ x in (1 : ℝ)..A, integrand4168 (x, y)) =
      fun A => -(∫ x in (1 : ℝ)..A, integrand4168 (y, x)) := by
    ext A
    simp_rw [Problem4168.integrand4168_swap _ y]
    exact intervalIntegral.integral_neg
  rw [heq]
  simpa only [neg_neg] using (tendsto_inner_integral_y_problem4168 hy).neg

/-- Lebesgue integrability of the outer `y`-integral of the second iterated integral. -/
public theorem integrableOn_iterated_yx_problem4168 :
    IntegrableOn (fun y : ℝ => ∫ x in Set.Ici (1 : ℝ), integrand4168 (x, y))
      (Set.Ici (1 : ℝ)) := by
  refine Problem4168.integrableOn_Ici_inv_one_add_sq.congr_fun (fun y hy => ?_)
    measurableSet_Ici
  exact (inner_integral_x_Ici_problem4168 (by linarith [hy.out])).symm

/-- Second iterated integral (`dy dx`):
`∫ y in Set.Ici 1, ∫ x in Set.Ici 1, integrand4168 (x, y) = Real.pi / 4`. -/
public theorem iterated_integral_yx_problem4168 :
    ∫ y in Set.Ici (1 : ℝ), ∫ x in Set.Ici (1 : ℝ), integrand4168 (x, y) =
      Real.pi / 4 := by
  have hcongr :
      (∫ y in Set.Ici (1 : ℝ), ∫ x in Set.Ici (1 : ℝ), integrand4168 (x, y)) =
        ∫ y in Set.Ici (1 : ℝ), 1 / (y ^ 2 + 1) :=
    setIntegral_congr_fun measurableSet_Ici (fun y hy =>
      inner_integral_x_Ici_problem4168 (by linarith [hy.out]))
  rw [hcongr, Problem4168.integral_Ici_inv_one_add_sq]

/-- Improper limit form of the second iterated integral (`B → +∞`). -/
public theorem tendsto_iterated_yx_problem4168 :
    Tendsto (fun B : ℝ => ∫ y in (1 : ℝ)..B, ∫ x in Set.Ici (1 : ℝ), integrand4168 (x, y))
      atTop (nhds (Real.pi / 4)) := by
  have heq : ∀ᶠ B : ℝ in atTop,
      (∫ y in (1 : ℝ)..B, ∫ x in Set.Ici (1 : ℝ), integrand4168 (x, y)) =
        -(∫ x in (1 : ℝ)..B, ∫ y in Set.Ici (1 : ℝ), integrand4168 (x, y)) := by
    refine eventually_atTop.mpr ⟨1, fun B hB => ?_⟩
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    have hym : y ∈ Set.Icc (1 : ℝ) B := by rwa [Set.uIcc_of_le hB] at hy
    rw [inner_integral_x_Ici_problem4168 (by linarith [hym.1]),
      inner_integral_y_Ici_problem4168 (by linarith [hym.1]), neg_neg]
  have hlim := tendsto_iterated_xy_problem4168.neg
  rw [neg_neg] at hlim
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-! ### Step 3: Growing-Rectangle Compact Exhaustions -/

/-- For every `k > 0`, `rectExhaust4168 k` is a monotone compact exhaustion of `domain4168`. -/
public theorem rectExhaust4168_compact_exhaustion_problem4168 {k : ℝ} (hk : 0 < k) :
    (∀ n : ℕ, IsCompact (rectExhaust4168 k n)) ∧
    Monotone (rectExhaust4168 k) ∧
    (∀ n : ℕ, rectExhaust4168 k n ⊆ domain4168) ∧
    (⋃ n : ℕ, rectExhaust4168 k n) = domain4168 ∧
    (∀ D : Set (ℝ × ℝ), IsCompact D → D ⊆ domain4168 →
      ∀ᶠ n : ℕ in atTop, D ⊆ rectExhaust4168 k n) := by
  have hcomp : ∀ n : ℕ, IsCompact (rectExhaust4168 k n) :=
    fun _ => isCompact_Icc.prod isCompact_Icc
  have hmono : Monotone (rectExhaust4168 k) := by
    intro m n hmn p hp
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨⟨hp.1.1, hp.1.2.trans (max_le_max_left 1 (mul_le_mul_of_nonneg_left hmn' hk.le))⟩,
      ⟨hp.2.1, hp.2.2.trans (max_le_max_left 1 hmn')⟩⟩
  have hsub : ∀ n : ℕ, rectExhaust4168 k n ⊆ domain4168 :=
    fun _ _ hp => ⟨hp.1.1, hp.2.1⟩
  have hcover : ∀ D : Set (ℝ × ℝ), IsCompact D → D ⊆ domain4168 →
      ∀ᶠ n : ℕ in atTop, D ⊆ rectExhaust4168 k n := by
    intro D hD hDsub
    rcases hD.isBounded.subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
    let M : ℝ := max (max 1 R) (R / k)
    refine eventually_atTop.mpr ⟨Nat.ceil M, fun n hn p hp => ?_⟩
    have hnM : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.mpr hn)
    have hRp : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
    have hx_le : p.1 ≤ R := (le_abs_self p.1).trans ((norm_fst_le p).trans hRp)
    have hy_le : p.2 ≤ R := (le_abs_self p.2).trans ((norm_snd_le p).trans hRp)
    have hR_le_n : R ≤ (n : ℝ) := ((le_max_right 1 R).trans (le_max_left _ _)).trans hnM
    have hR_le_kn : R ≤ k * (n : ℝ) := by
      have hdiv : R / k ≤ (n : ℝ) := (le_max_right _ _).trans hnM
      exact (div_le_iff₀ hk).mp hdiv |> fun h => by linarith
    have hpdom := hDsub hp
    exact ⟨⟨hpdom.1, hx_le.trans (hR_le_kn.trans (le_max_right 1 _))⟩,
      ⟨hpdom.2, hy_le.trans (hR_le_n.trans (le_max_right 1 _))⟩⟩
  have hunion : (⋃ n : ℕ, rectExhaust4168 k n) = domain4168 := by
    refine Subset.antisymm (iUnion_subset hsub) (fun p hp => ?_)
    rcases (hcover {p} isCompact_singleton (singleton_subset_iff.mpr hp)).exists with ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨n, hn (mem_singleton p)⟩
  exact ⟨hcomp, hmono, hsub, hunion, hcover⟩

/-- Continuous growing-rectangle limit (`k > 0`):
`∫ p in [1, k B] × [1, B], integrand4168 p → arctan k - π / 4` as `B → +∞`. -/
public theorem tendsto_rect_mul_problem4168 {k : ℝ} (hk : 0 < k) :
    Tendsto (fun B : ℝ => ∫ p in Set.Icc (1 : ℝ) (k * B) ×ˢ Set.Icc (1 : ℝ) B, integrand4168 p)
      atTop (nhds (Real.arctan k - Real.pi / 4)) := by
  have heq : ∀ᶠ B : ℝ in atTop,
      (∫ p in Set.Icc (1 : ℝ) (k * B) ×ˢ Set.Icc (1 : ℝ) B, integrand4168 p) =
        Real.arctan k - Real.arctan (1 / B) - Real.arctan (k * B) + Real.pi / 4 := by
    refine eventually_atTop.mpr ⟨max 1 (1 / k), fun B hB => ?_⟩
    have hB1 : 1 ≤ B := (le_max_left 1 (1 / k)).trans hB
    have hkB1 : 1 ≤ k * B := by
      have := (div_le_iff₀ hk).mp ((le_max_right 1 (1 / k)).trans hB)
      linarith
    rw [integral_rect_problem4168 hkB1 hB1, mul_div_cancel_right₀ k (by linarith)]
  have h1 : Tendsto (fun B : ℝ => Real.arctan (1 / B)) atTop (nhds 0) := by
    have hinv : Tendsto (fun B : ℝ => (1 : ℝ) / B) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp hinv
  have h2 : Tendsto (fun B : ℝ => Real.arctan (k * B)) atTop (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop hk)
  have hlim : Tendsto
      (fun B : ℝ => Real.arctan k - Real.arctan (1 / B) - Real.arctan (k * B) + Real.pi / 4)
      atTop (nhds (Real.arctan k - Real.pi / 4)) := by
    have ht := (((tendsto_const_nhds (x := Real.arctan k)).sub h1).sub h2).add
      (tendsto_const_nhds (x := Real.pi / 4))
    simpa only [show Real.arctan k - 0 - Real.pi / 2 + Real.pi / 4 =
      Real.arctan k - Real.pi / 4 by ring] using ht
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-- Sequential growing-rectangle limit (`k > 0`):
`∫ p in rectExhaust4168 k n, integrand4168 p → arctan k - π / 4`. -/
public theorem tendsto_rectExhaust4168_problem4168 {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∫ p in rectExhaust4168 k n, integrand4168 p)
      atTop (nhds (Real.arctan k - Real.pi / 4)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (∫ p in rectExhaust4168 k n, integrand4168 p) =
        ∫ p in Set.Icc (1 : ℝ) (k * (n : ℝ)) ×ˢ Set.Icc (1 : ℝ) (n : ℝ), integrand4168 p := by
    refine eventually_atTop.mpr ⟨Nat.ceil (max 1 (1 / k)), fun n hn => ?_⟩
    have hn' : max 1 (1 / k) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have h1 : 1 ≤ (n : ℝ) := (le_max_left 1 (1 / k)).trans hn'
    have hk1 : 1 ≤ k * (n : ℝ) := by
      have := (div_le_iff₀ hk).mp ((le_max_right 1 (1 / k)).trans hn')
      linarith
    simp only [rectExhaust4168, max_eq_right hk1, max_eq_right h1]
  exact ((tendsto_rect_mul_problem4168 hk).comp tendsto_natCast_atTop_atTop).congr'
    (heq.mono fun _ h => h.symm)

/-- Square integral identity (`1 ≤ B`): the integral over `[1, B] × [1, B]` vanishes identically. -/
public theorem integral_square_eq_zero_problem4168 {B : ℝ} (hB : 1 ≤ B) :
    ∫ p in Set.Icc (1 : ℝ) B ×ˢ Set.Icc (1 : ℝ) B, integrand4168 p = 0 := by
  rw [integral_rect_problem4168 hB hB, div_self (by linarith), Real.arctan_one, one_div,
    Real.arctan_inv_of_pos (by linarith)]
  ring

/-- Concrete exhaustion limit for `k = √3`: converges to `π / 12`. -/
public theorem tendsto_rectExhaust4168_sqrt_three_problem4168 :
    Tendsto (fun n : ℕ => ∫ p in rectExhaust4168 (Real.sqrt 3) n, integrand4168 p)
      atTop (nhds (Real.pi / 12)) := by
  have h := tendsto_rectExhaust4168_problem4168 (k := Real.sqrt 3) (by positivity)
  rw [Real.arctan_sqrt_three] at h
  simpa only [show Real.pi / 3 - Real.pi / 4 = Real.pi / 12 by ring] using h

/-- Concrete exhaustion limit for `[1, n²] × [1, n]`: converges to `π / 4`. -/
public theorem tendsto_rect_n_sq_n_problem4168 :
    Tendsto (fun n : ℕ =>
        ∫ p in Set.Icc (1 : ℝ) ((n : ℝ) ^ 2) ×ˢ Set.Icc (1 : ℝ) (n : ℝ), integrand4168 p)
      atTop (nhds (Real.pi / 4)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (∫ p in Set.Icc (1 : ℝ) ((n : ℝ) ^ 2) ×ˢ Set.Icc (1 : ℝ) (n : ℝ), integrand4168 p) =
        Real.arctan (n : ℝ) - Real.arctan (1 / (n : ℝ)) -
          Real.arctan ((n : ℝ) ^ 2) + Real.pi / 4 := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [integral_rect_problem4168 hn2 hn1,
      show (n : ℝ) ^ 2 / (n : ℝ) = (n : ℝ) by field_simp [show (n : ℝ) ≠ 0 by linarith]]
  have h_n : Tendsto (fun n : ℕ => Real.arctan (n : ℝ)) atTop (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop
  have h_inv : Tendsto (fun n : ℕ => Real.arctan (1 / (n : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp h0
  have h_sq : Tendsto (fun n : ℕ => Real.arctan ((n : ℝ) ^ 2)) atTop (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlim := ((h_n.sub h_inv).sub h_sq).add (tendsto_const_nhds (x := Real.pi / 4))
  rw [show Real.pi / 2 - 0 - Real.pi / 2 + Real.pi / 4 = Real.pi / 4 by ring] at hlim
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-- Concrete exhaustion limit for `[1, n] × [1, n²]`: converges to `-π / 4`. -/
public theorem tendsto_rect_n_n_sq_problem4168 :
    Tendsto (fun n : ℕ =>
        ∫ p in Set.Icc (1 : ℝ) (n : ℝ) ×ˢ Set.Icc (1 : ℝ) ((n : ℝ) ^ 2), integrand4168 p)
      atTop (nhds (-(Real.pi / 4))) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (∫ p in Set.Icc (1 : ℝ) (n : ℝ) ×ˢ Set.Icc (1 : ℝ) ((n : ℝ) ^ 2), integrand4168 p) =
        -(∫ p in Set.Icc (1 : ℝ) ((n : ℝ) ^ 2) ×ˢ Set.Icc (1 : ℝ) (n : ℝ), integrand4168 p) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [integral_rect_problem4168 hn1 hn2, integral_rect_problem4168 hn2 hn1]
    have hdiv : (n : ℝ) ^ 2 / (n : ℝ) = (n : ℝ) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith]
    have hinv1 : (n : ℝ) / (n : ℝ) ^ 2 = (n : ℝ)⁻¹ := by
      field_simp [show (n : ℝ) ≠ 0 by linarith]
    have hinv2 : (1 : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := one_div _
    have hinv3 : (1 : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := one_div _
    rw [hdiv, hinv1, hinv2, hinv3, Real.arctan_inv_of_pos (by linarith),
      Real.arctan_inv_of_pos (by positivity)]
    ring
  exact tendsto_rect_n_sq_n_problem4168.neg.congr' (heq.mono fun _ h => h.symm)

/-! ### Step 4: Divergence of the Double Integral & Positive-Region Blow-Up -/

/-- The integrand is not Lebesgue integrable on `domain4168` (conflicting exhaustion limits). -/
public theorem not_integrableOn_domain4168 :
    ¬ IntegrableOn integrand4168 domain4168 := by
  intro hint
  have hdom_meas : MeasurableSet domain4168 := by
    rw [Problem4168.domain4168_eq_prod]
    exact measurableSet_Ici.prod measurableSet_Ici
  have hlim_exhaust : ∀ {k : ℝ}, 0 < k →
      Tendsto (fun n : ℕ => ∫ p in rectExhaust4168 k n, integrand4168 p)
        atTop (nhds (∫ p in domain4168, integrand4168 p)) := by
    intro k hk
    rcases rectExhaust4168_compact_exhaustion_problem4168 hk with ⟨hcomp, hmono, hsub, hunion, _⟩
    let μ := volume.restrict domain4168
    let F : ℕ → ℝ × ℝ → ℝ := fun n => (rectExhaust4168 k n).indicator integrand4168
    have hmeas : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
      hint.aestronglyMeasurable.indicator (hcomp n).measurableSet
    have hbd : ∀ n, ∀ᵐ p ∂μ, ‖F n p‖ ≤ ‖integrand4168 p‖ := fun n =>
      ae_of_all _ (fun p => norm_indicator_le_norm_self integrand4168 p)
    have hpt : ∀ᵐ p ∂μ, Tendsto (fun n => F n p) atTop (nhds (integrand4168 p)) := by
      refine ae_restrict_of_forall_mem hdom_meas (fun p hp => ?_)
      have hpU : p ∈ ⋃ n, rectExhaust4168 k n := hunion ▸ hp
      rcases mem_iUnion.mp hpU with ⟨N, hN⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      exact (Set.indicator_of_mem (hmono hn hN) integrand4168).symm
    have hdct := tendsto_integral_of_dominated_convergence (fun p => ‖integrand4168 p‖)
      hmeas hint.norm hbd hpt
    have hcongr : ∀ n,
        (∫ p, F n p ∂μ) = ∫ p in rectExhaust4168 k n, integrand4168 p := by
      intro n
      dsimp only [F, μ]
      rw [MeasureTheory.integral_indicator (hcomp n).measurableSet,
        Measure.restrict_restrict (hcomp n).measurableSet,
        inter_eq_left.mpr (hsub n)]
    simpa only [hcongr] using hdct
  have h0 : (0 : ℝ) = ∫ p in domain4168, integrand4168 p := by
    have ht1 := tendsto_rectExhaust4168_problem4168 (k := 1) one_pos
    rw [Real.arctan_one, sub_self] at ht1
    exact tendsto_nhds_unique ht1 (hlim_exhaust one_pos)
  have hpi12 : Real.pi / 12 = ∫ p in domain4168, integrand4168 p :=
    tendsto_nhds_unique tendsto_rectExhaust4168_sqrt_three_problem4168
      (hlim_exhaust (by positivity : (0 : ℝ) < Real.sqrt 3))
  exact Real.pi_ne_zero (by linarith)

/-- Exact integral over the truncated positive region `{(x, y) | 1 ≤ y ≤ x ≤ A}` (`1 ≤ A`). -/
public theorem integral_posTriangle_problem4168 {A : ℝ} (hA : 1 ≤ A) :
    ∫ p in {p : ℝ × ℝ | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ A}, integrand4168 p =
      (1 / 2 : ℝ) * Real.log A - (Real.arctan A - Real.pi / 4) := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ A}
  have hT_sub_sq : T ⊆ Set.Icc (1 : ℝ) A ×ˢ Set.Icc (1 : ℝ) A := by
    rintro ⟨x, y⟩ ⟨hy1, hyx, hxA⟩
    exact ⟨⟨hy1.trans hyx, hxA⟩, ⟨hy1, hyx.trans hxA⟩⟩
  have hT_meas : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  have hT_int : Integrable (T.indicator integrand4168) (volume.prod volume) := by
    have hsq_int : IntegrableOn integrand4168 (Set.Icc (1 : ℝ) A ×ˢ Set.Icc (1 : ℝ) A) :=
      (Problem4168.continuousOn_integrand_domain.mono
        (fun _ (hp : _ ∈ Set.Icc (1 : ℝ) A ×ˢ Set.Icc (1 : ℝ) A) =>
          ⟨hp.1.1, hp.2.1⟩)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hTint : IntegrableOn integrand4168 T := hsq_int.mono_set hT_sub_sq
    exact (integrable_indicator_iff hT_meas).mpr hTint
  rw [← MeasureTheory.integral_indicator hT_meas,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hT_int]
  have hinner : (fun x : ℝ => ∫ y : ℝ, T.indicator integrand4168 (x, y)) =
      (Set.Icc (1 : ℝ) A).indicator (fun x => 1 / (2 * x) - 1 / (x ^ 2 + 1)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (1 : ℝ) A
    · rw [Set.indicator_of_mem hx]
      have hind : (fun y : ℝ => T.indicator integrand4168 (x, y)) =
          (Set.Icc (1 : ℝ) x).indicator (fun y => integrand4168 (x, y)) := by
        ext y
        by_cases hy : y ∈ Set.Icc (1 : ℝ) x
        · have hm : (x, y) ∈ T := ⟨hy.1, hy.2, hx.2⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy]
        · have hn : (x, y) ∉ T := fun hm => hy ⟨hm.1, hm.2.1⟩
          rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hy]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1,
        inner_integral_y_problem4168 (by linarith [hx.1]) x]
      have hx0 : x ≠ 0 := by linarith [hx.1]
      field_simp [hx0]
      ring
    · rw [Set.indicator_of_notMem hx]
      have h0 : (fun y : ℝ => T.indicator integrand4168 (x, y)) = fun _ => (0 : ℝ) := by
        ext y
        exact Set.indicator_of_notMem
          (fun (hm : (x, y) ∈ T) => hx ⟨hm.1.trans hm.2.1, hm.2.2⟩) _
      rw [h0, MeasureTheory.integral_zero]
  rw [hinner, MeasureTheory.integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA]
  have hd1 : ∀ x ∈ Set.uIcc (1 : ℝ) A,
      HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log t) (1 / (2 * x)) x := by
    intro x hx
    have hxm : x ∈ Set.Icc (1 : ℝ) A := by rwa [Set.uIcc_of_le hA] at hx
    exact ((Real.hasDerivAt_log (by linarith [hxm.1])).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hc1 : ContinuousOn (fun x : ℝ => 1 / (2 * x)) (Set.uIcc (1 : ℝ) A) := by
    rw [Set.uIcc_of_le hA]
    exact ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => by linarith [hx.1])
  have hi1 : IntervalIntegrable (fun x : ℝ => 1 / (2 * x)) volume 1 A :=
    hc1.intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + 1)) volume 1 A :=
    (Continuous.div continuous_const (by fun_prop) (fun x => by positivity)).intervalIntegrable 1 A
  rw [intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1]
  have h2 := Problem4168.integral_c_div_sq_add_sq (c := 1) one_pos A
  simp only [show ∀ x : ℝ, x ^ 2 + 1 ^ 2 = x ^ 2 + 1 by intro x; ring, div_one,
    Real.arctan_one] at h2
  rw [h2, Real.log_one]
  ring

/-- The integral over the truncated positive region tends to `+∞` as `A → +∞`. -/
public theorem tendsto_posTriangle_atTop_problem4168 :
    Tendsto
      (fun A : ℝ => ∫ p in {p : ℝ × ℝ | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ A}, integrand4168 p)
      atTop atTop := by
  have heq : ∀ᶠ A : ℝ in atTop,
      (∫ p in {p : ℝ × ℝ | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ A}, integrand4168 p) =
        (1 / 2 : ℝ) * Real.log A - (Real.arctan A - Real.pi / 4) :=
    eventually_atTop.mpr ⟨1, fun A hA => integral_posTriangle_problem4168 hA⟩
  have hlog : Tendsto (fun A : ℝ => (1 / 2 : ℝ) * Real.log A) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have hsub : Tendsto (fun A : ℝ => -(Real.arctan A - Real.pi / 4))
      atTop (nhds (-(Real.pi / 4))) := by
    have hatan : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h := (hatan.sub tendsto_const_nhds (b := Real.pi / 4)).neg
    simpa only [show -(Real.pi / 2 - Real.pi / 4) = -(Real.pi / 4) by ring] using h
  have hsum : Tendsto (fun A : ℝ => (1 / 2 : ℝ) * Real.log A - (Real.arctan A - Real.pi / 4))
      atTop atTop := by
    simpa only [sub_eq_add_neg] using hlog.atTop_add hsub
  exact hsum.congr' (heq.mono fun _ h => h.symm)

/-- The integrand is not Lebesgue integrable on the positive region `posRegion4168`. -/
public theorem not_integrableOn_posRegion4168 :
    ¬ IntegrableOn integrand4168 posRegion4168 := by
  intro hint
  let C : ℝ := ∫ p in posRegion4168, integrand4168 p
  have hpos_nn : ∀ p ∈ posRegion4168, 0 ≤ integrand4168 p := by
    rintro ⟨x, y⟩ ⟨hy1, hyx⟩
    simp only [integrand4168]
    exact div_nonneg (by nlinarith) (by positivity)
  have hbd : ∀ᶠ A : ℝ in atTop,
      (∫ p in {p : ℝ × ℝ | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ A}, integrand4168 p) ≤ C := by
    refine eventually_atTop.mpr ⟨1, fun A _ => ?_⟩
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)) hpos_nn)
      (Eventually.of_forall (fun _ hp => ⟨hp.1, hp.2.1⟩))
  have hgt : ∀ᶠ A : ℝ in atTop,
      C + 1 ≤ ∫ p in {p : ℝ × ℝ | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ A}, integrand4168 p :=
    tendsto_posTriangle_atTop_problem4168.eventually (eventually_ge_atTop (C + 1))
  rcases (hbd.and hgt).exists with ⟨A, hle, hge⟩
  linarith

/-- The absolute value `|integrand4168|` is not Lebesgue integrable on `domain4168`. -/
public theorem not_integrableOn_abs_domain4168 :
    ¬ IntegrableOn (fun p : ℝ × ℝ => |integrand4168 p|) domain4168 := by
  intro hint
  have hpos_sub : posRegion4168 ⊆ domain4168 := fun _ hp => ⟨hp.1.trans hp.2, hp.1⟩
  have hpos_int : IntegrableOn (fun p : ℝ × ℝ => |integrand4168 p|) posRegion4168 :=
    hint.mono_set hpos_sub
  refine not_integrableOn_posRegion4168 ?_
  refine hpos_int.congr_fun (fun p hp => ?_)
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
  exact abs_of_nonneg (div_nonneg (by nlinarith [hp.1, hp.2]) (by positivity))

/-! ### Optional `EuclideanSpace ℝ (Fin 2)` Equivalences -/

namespace Problem4168

private noncomputable def euc2ToCart : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma mp_euc2ToCart : MeasurePreserving euc2ToCart volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma euc2ToCart_symm_coords (x y : ℝ) :
    euc2ToCart.symm (x, y) 0 = x ∧ euc2ToCart.symm (x, y) 1 = y := by
  have h : euc2ToCart (euc2ToCart.symm (x, y)) = (x, y) := euc2ToCart.apply_symm_apply (x, y)
  rcases Prod.ext_iff.mp h with ⟨h0, h1⟩
  exact ⟨h0, h1⟩

private lemma integrand_euc2_comp_eq :
    (fun v : EuclideanSpace ℝ (Fin 2) =>
        (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2) ∘ euc2ToCart.symm = integrand4168 := by
  ext ⟨x, y⟩
  rcases euc2ToCart_symm_coords x y with ⟨h0, h1⟩
  simp only [Function.comp_apply, integrand4168, h0, h1]

end Problem4168

/-- `EuclideanSpace ℝ (Fin 2)` growing-rectangle limit (`k > 0`) for Demidovich Problem 4168. -/
public theorem tendsto_rect_mul_euclidean_problem4168 {k : ℝ} (hk : 0 < k) :
    Tendsto
      (fun B : ℝ =>
        ∫ v in {v : EuclideanSpace ℝ (Fin 2) |
            1 ≤ v 0 ∧ v 0 ≤ k * B ∧ 1 ≤ v 1 ∧ v 1 ≤ B},
          (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2)
      atTop (nhds (Real.arctan k - Real.pi / 4)) := by
  have hcongr : ∀ B : ℝ,
      (∫ v in {v : EuclideanSpace ℝ (Fin 2) |
          1 ≤ v 0 ∧ v 0 ≤ k * B ∧ 1 ≤ v 1 ∧ v 1 ≤ B},
        (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2) =
        ∫ p in Set.Icc (1 : ℝ) (k * B) ×ˢ Set.Icc (1 : ℝ) B, integrand4168 p := by
    intro B
    have hpre := (Problem4168.mp_euc2ToCart.symm.setIntegral_preimage_emb
      Problem4168.euc2ToCart.symm.measurableEmbedding
      (fun v : EuclideanSpace ℝ (Fin 2) =>
        (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2)
      {v : EuclideanSpace ℝ (Fin 2) |
        1 ≤ v 0 ∧ v 0 ≤ k * B ∧ 1 ≤ v 1 ∧ v 1 ≤ B}).symm
    have hset : Problem4168.euc2ToCart.symm ⁻¹'
        {v : EuclideanSpace ℝ (Fin 2) |
          1 ≤ v 0 ∧ v 0 ≤ k * B ∧ 1 ≤ v 1 ∧ v 1 ≤ B} =
        Set.Icc (1 : ℝ) (k * B) ×ˢ Set.Icc (1 : ℝ) B := by
      ext ⟨x, y⟩
      rcases Problem4168.euc2ToCart_symm_coords x y with ⟨h0, h1⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, h0, h1]
      tauto
    rw [hset] at hpre
    have hf : ∀ p : ℝ × ℝ,
        ((Problem4168.euc2ToCart.symm p 0) ^ 2 - (Problem4168.euc2ToCart.symm p 1) ^ 2) /
          ((Problem4168.euc2ToCart.symm p 0) ^ 2 + (Problem4168.euc2ToCart.symm p 1) ^ 2) ^ 2 =
          integrand4168 p := fun p => congrFun Problem4168.integrand_euc2_comp_eq p
    simpa only [hf] using hpre
  simp_rw [hcongr]
  exact tendsto_rect_mul_problem4168 hk

/-- `EuclideanSpace ℝ (Fin 2)` non-integrability for Demidovich Problem 4168. -/
public theorem not_integrableOn_euclidean_problem4168 :
    ¬ IntegrableOn
      (fun v : EuclideanSpace ℝ (Fin 2) =>
        (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2)
      {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ v 0 ∧ 1 ≤ v 1} := by
  intro hint
  have hcomp := (Problem4168.mp_euc2ToCart.symm.integrableOn_comp_preimage
    Problem4168.euc2ToCart.symm.measurableEmbedding
    (f := fun v : EuclideanSpace ℝ (Fin 2) =>
      (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2)
    (s := {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ v 0 ∧ 1 ≤ v 1})).mpr hint
  have hset : Problem4168.euc2ToCart.symm ⁻¹'
      {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ v 0 ∧ 1 ≤ v 1} = domain4168 := by
    ext ⟨x, y⟩
    rcases Problem4168.euc2ToCart_symm_coords x y with ⟨h0, h1⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, domain4168, h0, h1]
  rw [hset, Problem4168.integrand_euc2_comp_eq] at hcomp
  exact not_integrableOn_domain4168 hcomp
