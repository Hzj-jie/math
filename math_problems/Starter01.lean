/-
Problem (`starter:1` — Real Analysis):
Prove that
  lim_{n → ∞} ∫ x in 0..n, (1 - x / n) ^ n * exp (x / 2) dx = 2.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Problem `starter:1` — Real Analysis

Formalization of
`Filter.Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(n : ℝ), (1 - x / n) ^ n * Real.exp (x / 2))`
to `nhds 2` along `Filter.atTop`, via elementary exponential bounds `1 + u ≤ exp u` and
the squeeze theorem.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

namespace Starter01

private noncomputable def I (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(n : ℝ), (1 - x / (n : ℝ)) ^ n * Real.exp (x / 2)

private noncomputable def U (n : ℕ) : ℝ :=
  2 - 2 * Real.exp (-(n : ℝ) / 2)

private noncomputable def a (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ)) + Real.sqrt (n : ℝ) / (2 * (n : ℝ) ^ 2)

private noncomputable def L (n : ℕ) : ℝ :=
  (1 - (1 - a n * Real.sqrt (n : ℝ)) ^ (n + 1)) / (a n * ((n : ℝ) + 1))

private lemma upper_bound {n : ℕ} (hn : 1 ≤ n) : I n ≤ U n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_eval : ∫ x in (0 : ℝ)..(n : ℝ), Real.exp (-x / 2) = U n := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ => -2 * Real.exp (-t / 2)) (Real.exp (-x / 2)) x := by
      intro x _
      have hexp := ((Real.hasDerivAt_exp (-x / 2)).comp x
        ((hasDerivAt_id x).neg.div_const (2 : ℝ))).const_mul (-2 : ℝ)
      rw [show (fun t : ℝ => -2 * Real.exp (-t / 2)) =
            (fun y : ℝ => -2 * (Real.exp ∘ fun x : ℝ => (-id) x / 2) y) by
          ext t
          simp [neg_div],
        show Real.exp (-x / 2) = -2 * (Real.exp (-x / 2) * (-1 / 2)) by ring]
      exact hexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t / 2)).intervalIntegrable 0 n)]
    simp [U]
    ring
  rw [← h_eval]
  refine intervalIntegral.integral_mono_on hn_pos.le
    ((by fun_prop : Continuous fun x : ℝ =>
      (1 - x / (n : ℝ)) ^ n * Real.exp (x / 2)).intervalIntegrable 0 n)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2)).intervalIntegrable 0 n)
    ?_
  intro x hx
  have hxn : x ≤ (n : ℝ) := hx.2
  have hbase_nonneg : 0 ≤ 1 - x / (n : ℝ) := by
    linarith [div_le_one_of_le₀ hxn hn_pos.le]
  have hbase_le : 1 - x / (n : ℝ) ≤ Real.exp (-x / (n : ℝ)) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(x / (n : ℝ)))]
  have hpow : (1 - x / (n : ℝ)) ^ n ≤ Real.exp (-x) := by
    calc
      (1 - x / (n : ℝ)) ^ n ≤ (Real.exp (-x / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ hbase_nonneg hbase_le n
      _ = Real.exp ((n : ℝ) * (-x / (n : ℝ))) := (Real.exp_nat_mul (-x / (n : ℝ)) n).symm
      _ = Real.exp (-x) := by
        congr 1
        field_simp
  calc
    (1 - x / (n : ℝ)) ^ n * Real.exp (x / 2) ≤ Real.exp (-x) * Real.exp (x / 2) := by
      gcongr
    _ = Real.exp (-x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

private lemma tendsto_U : Filter.Tendsto U Filter.atTop (nhds (2 : ℝ)) := by
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const two_pos
  unfold U
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hexp)

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp [a]
  positivity

private lemma a_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    a n * Real.sqrt (n : ℝ) = 1 / (2 * Real.sqrt (n : ℝ)) + 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  dsimp [a]
  field_simp
  nlinarith [hsq]

private lemma a_mul_sqrt_le_one {n : ℕ} (hn : 1 ≤ n) : a n * Real.sqrt (n : ℝ) ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  rw [a_mul_sqrt hn]
  have h1 : 1 / (2 * Real.sqrt (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

private lemma lower_bound {n : ℕ} (hn : 1 ≤ n) : L n ≤ I n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_pos : 0 < a n := a_pos hn
  have hs_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hs_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    nlinarith [Real.mul_self_sqrt hn_pos.le]
  let g : ℝ → ℝ := fun x => (1 - x / (2 * (n : ℝ)) - x ^ 2 / (2 * (n : ℝ) ^ 2)) ^ n
  have hg_cont : Continuous g := by fun_prop
  have hstep1 : ∫ x in (0 : ℝ)..(n : ℝ), g x ≤ I n := by
    refine intervalIntegral.integral_mono_on hn_pos.le (hg_cont.intervalIntegrable 0 n)
      ((by fun_prop : Continuous fun x : ℝ =>
        (1 - x / (n : ℝ)) ^ n * Real.exp (x / 2)).intervalIntegrable 0 n)
      ?_
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxn : x ≤ (n : ℝ) := hx.2
    have h1 : 0 ≤ 1 - x / (n : ℝ) := by
      linarith [div_le_one_of_le₀ hxn hn_pos.le]
    have h2 : 0 ≤ 1 + x / (2 * (n : ℝ)) := by positivity
    have hexp : (1 + x / (2 * (n : ℝ))) ^ n ≤ Real.exp (x / 2) := by
      calc
        (1 + x / (2 * (n : ℝ))) ^ n ≤ (Real.exp (x / (2 * (n : ℝ)))) ^ n := by
          refine pow_le_pow_left₀ h2 ?_ n
          linarith [Real.add_one_le_exp (x / (2 * (n : ℝ)))]
        _ = Real.exp ((n : ℝ) * (x / (2 * (n : ℝ)))) :=
          (Real.exp_nat_mul (x / (2 * (n : ℝ))) n).symm
        _ = Real.exp (x / 2) := by
          congr 1
          field_simp
    have halg : (1 - x / (n : ℝ)) * (1 + x / (2 * (n : ℝ))) =
        1 - x / (2 * (n : ℝ)) - x ^ 2 / (2 * (n : ℝ) ^ 2) := by
      field_simp
      ring
    calc
      g x = ((1 - x / (n : ℝ)) * (1 + x / (2 * (n : ℝ)))) ^ n := by
        dsimp [g]
        rw [halg]
      _ = (1 - x / (n : ℝ)) ^ n * (1 + x / (2 * (n : ℝ))) ^ n := mul_pow _ _ n
      _ ≤ (1 - x / (n : ℝ)) ^ n * Real.exp (x / 2) := by gcongr
  have hstep2 : ∫ x in (0 : ℝ)..Real.sqrt (n : ℝ), g x ≤ ∫ x in (0 : ℝ)..(n : ℝ), g x := by
    refine intervalIntegral.integral_mono_interval le_rfl hs_nonneg hs_le_n ?_
      (hg_cont.intervalIntegrable 0 n)
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hxn : x ≤ (n : ℝ) := hx.2
    have h1 : 0 ≤ 1 - x / (n : ℝ) := by linarith [div_le_one_of_le₀ hxn hn_pos.le]
    have h2 : 0 ≤ 1 + x / (2 * (n : ℝ)) := by positivity
    have halg : (1 - x / (n : ℝ)) * (1 + x / (2 * (n : ℝ))) =
        1 - x / (2 * (n : ℝ)) - x ^ 2 / (2 * (n : ℝ) ^ 2) := by
      field_simp
      ring
    dsimp [g]
    rw [← halg]
    exact pow_nonneg (mul_nonneg h1 h2) n
  have hstep3 : ∫ x in (0 : ℝ)..Real.sqrt (n : ℝ), (1 - a n * x) ^ n ≤
      ∫ x in (0 : ℝ)..Real.sqrt (n : ℝ), g x := by
    refine intervalIntegral.integral_mono_on hs_nonneg
      ((by fun_prop : Continuous fun x : ℝ => (1 - a n * x) ^ n).intervalIntegrable 0
        (Real.sqrt n))
      (hg_cont.intervalIntegrable 0 (Real.sqrt n)) ?_
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxs : x ≤ Real.sqrt (n : ℝ) := hx.2
    have hax : a n * x ≤ 1 := calc
      a n * x ≤ a n * Real.sqrt (n : ℝ) := by gcongr
      _ ≤ 1 := a_mul_sqrt_le_one hn
    have hsq_le : x ^ 2 ≤ Real.sqrt (n : ℝ) * x := by nlinarith
    have hineq : 1 - a n * x ≤ 1 - x / (2 * (n : ℝ)) - x ^ 2 / (2 * (n : ℝ) ^ 2) := by
      have hdiv : x ^ 2 / (2 * (n : ℝ) ^ 2) ≤ (Real.sqrt (n : ℝ) * x) / (2 * (n : ℝ) ^ 2) := by
        gcongr
      dsimp [a]
      linarith [show (1 / (2 * (n : ℝ)) + Real.sqrt (n : ℝ) / (2 * (n : ℝ) ^ 2)) * x =
        x / (2 * (n : ℝ)) + (Real.sqrt (n : ℝ) * x) / (2 * (n : ℝ) ^ 2) by ring]
    exact pow_le_pow_left₀ (by linarith) hineq n
  have hstep4 : ∫ x in (0 : ℝ)..Real.sqrt (n : ℝ), (1 - a n * x) ^ n = L n := by
    have hden_ne : a n * ((n : ℝ) + 1) ≠ 0 := by positivity
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.sqrt (n : ℝ)),
        HasDerivAt (fun t : ℝ => -((1 - a n * t) ^ (n + 1)) / (a n * ((n : ℝ) + 1)))
          ((1 - a n * x) ^ n) x := by
      intro x _
      have hinner : HasDerivAt (fun t : ℝ => 1 - a n * t) (-a n) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul (a n))
        rw [show (fun t : ℝ => 1 - a n * t) = (fun i => 1 - a n * id i) by ext t; rfl,
          show (-a n : ℝ) = 0 - a n * 1 by ring]
        exact h
      have hpow : HasDerivAt (fun t : ℝ => (1 - a n * t) ^ (n + 1))
          ((((n + 1 : ℕ) : ℝ)) * (1 - a n * x) ^ n * (-a n)) x :=
        hinner.fun_pow (n + 1)
      have hquot := hpow.fun_neg.div_const (a n * ((n : ℝ) + 1))
      rw [show (fun t : ℝ => -((1 - a n * t) ^ (n + 1)) / (a n * ((n : ℝ) + 1))) =
            (fun y => -(1 - a n * y) ^ (n + 1) / (a n * ((n : ℝ) + 1))) by ext t; rfl,
        show (1 - a n * x) ^ n = -(((n + 1 : ℕ) : ℝ) * (1 - a n * x) ^ n * (-a n)) /
            (a n * ((n : ℝ) + 1)) by push_cast; field_simp]
      exact hquot
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => (1 - a n * x) ^ n).intervalIntegrable 0
        (Real.sqrt n))]
    simp only [mul_zero, sub_zero, one_pow, L]
    ring
  linarith

private lemma tendsto_L : Filter.Tendsto L Filter.atTop (nhds (2 : ℝ)) := by
  have hsqrt_top : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_n : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv_s : Filter.Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hcoef_alg : Filter.Tendsto
      (fun n : ℕ => (2 : ℝ) / ((1 + (Real.sqrt (n : ℝ))⁻¹) * (1 + (n : ℝ)⁻¹)))
      Filter.atTop (nhds 2) := by
    have hden : Filter.Tendsto (fun n : ℕ => (1 + (Real.sqrt (n : ℝ))⁻¹) * (1 + (n : ℝ)⁻¹))
        Filter.atTop (nhds ((1 + 0) * (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_s).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_n)
    have hinv : Filter.Tendsto
        (fun n : ℕ => ((1 + (Real.sqrt (n : ℝ))⁻¹) * (1 + (n : ℝ)⁻¹))⁻¹)
        Filter.atTop (nhds (((1 + 0) * (1 + 0))⁻¹)) :=
      hden.inv₀ (by norm_num)
    simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
  have hcoef : Filter.Tendsto (fun n : ℕ => 1 / (a n * ((n : ℝ) + 1))) Filter.atTop (nhds 2) := by
    refine hcoef_alg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    dsimp [a]
    field_simp
    nlinarith [hsq]
  have htail : Filter.Tendsto (fun n : ℕ => (1 - a n * Real.sqrt (n : ℝ)) ^ (n + 1))
      Filter.atTop (nhds 0) := by
    have hupper_tail : Filter.Tendsto (fun n : ℕ => Real.exp (-Real.sqrt (n : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (Filter.tendsto_neg_atTop_atBot.comp hsqrt_top).atBot_div_const two_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tail ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact pow_nonneg (sub_nonneg.mpr (a_mul_sqrt_le_one hn)) (n + 1)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hbase_le : 1 - a n * Real.sqrt (n : ℝ) ≤ Real.exp (-(a n * Real.sqrt (n : ℝ))) := by
        linarith [Real.add_one_le_exp (-(a n * Real.sqrt (n : ℝ)))]
      have hpow_le : (1 - a n * Real.sqrt (n : ℝ)) ^ (n + 1) ≤
          Real.exp (-(((n + 1 : ℕ) : ℝ) * (a n * Real.sqrt (n : ℝ)))) := by
        calc
          (1 - a n * Real.sqrt (n : ℝ)) ^ (n + 1) ≤
              (Real.exp (-(a n * Real.sqrt (n : ℝ)))) ^ (n + 1) :=
            pow_le_pow_left₀ (sub_nonneg.mpr (a_mul_sqrt_le_one hn)) hbase_le (n + 1)
          _ = Real.exp (((n + 1 : ℕ) : ℝ) * -(a n * Real.sqrt (n : ℝ))) :=
            (Real.exp_nat_mul _ (n + 1)).symm
          _ = Real.exp (-(((n + 1 : ℕ) : ℝ) * (a n * Real.sqrt (n : ℝ)))) := by
            congr 1; ring
      have hexp_arg :
          -(((n + 1 : ℕ) : ℝ) * (a n * Real.sqrt (n : ℝ))) ≤ -Real.sqrt (n : ℝ) / 2 := by
        rw [a_mul_sqrt hn]
        push_cast
        have h_extra : 0 ≤ (((n : ℝ) + 1) * (1 / (2 * (n : ℝ)))) := by positivity
        have h_main : Real.sqrt (n : ℝ) / 2 ≤ ((n : ℝ) + 1) * (1 / (2 * Real.sqrt (n : ℝ))) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          nlinarith [hsq]
        linarith
      exact hpow_le.trans (Real.exp_le_exp.mpr hexp_arg)
  have hL_eq : L = fun n : ℕ =>
      (1 - (1 - a n * Real.sqrt (n : ℝ)) ^ (n + 1)) * (1 / (a n * ((n : ℝ) + 1))) := by
    ext n
    simp [L, div_eq_mul_inv]
  rw [hL_eq]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htail).mul hcoef

end Starter01

/-- Problem `starter:1`: `lim_{n → ∞} ∫ x in 0..n, (1 - x / n)^n * exp (x / 2) = 2`. -/
public theorem starter_1 :
    Filter.Tendsto
      (fun n : ℕ =>
        ∫ x in (0 : ℝ)..(n : ℝ), (1 - x / (n : ℝ)) ^ n * Real.exp (x / 2))
      Filter.atTop (nhds (2 : ℝ)) := by
  change Filter.Tendsto Starter01.I Filter.atTop (nhds (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' Starter01.tendsto_L Starter01.tendsto_U ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact Starter01.lower_bound hn
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact Starter01.upper_bound hn
