/-
Problem: Demidovich Problem 4167 (PDF p. 315 / book p. 303 — Improper Double Integrals, §9)
Prove that for positive integers n ≥ 1:
  lim_{n → ∞} ∬_{|x| ≤ n, |y| ≤ n} sin(x² + y²) dx dy = π,
whereas
  lim_{n → ∞} ∬_{x² + y² ≤ 2π n} sin(x² + y²) dx dy = 0.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4167 — Exhaustion-Dependent Limits of `∬ sin(x² + y²) dx dy`

Formalization of Demidovich Problem 4167 over both Cartesian `ℝ × ℝ` and
`EuclideanSpace ℝ (Fin 2)`:
1. **Disk limit (`= 0`)**: via polar coordinates (`integral_comp_polarCoord_symm`), for every
   `n : ℕ`, `∬_{x² + y² ≤ 2πn} sin(x² + y²) dx dy = π (1 - cos(2πn)) = 0`, hence `→ 0`.
2. **Square limit (`→ π`) via 8-fold octant reduction & IBP**:
   - By reflection and coordinate-swap symmetry,
     `∬_{|x| ≤ n, |y| ≤ n} sin(x² + y²) = 8 * ∬_{0 ≤ y ≤ x ≤ n} sin(x² + y²)`.
   - Polar coordinates on `{0 < θ < π / 4, 0 < r ≤ n / cos θ}` evaluate this to
     `π - 4 * ∫ θ in 0..(π / 4), cos(n² / cos² θ)`.
   - The substitution `x = 1 / cos² θ` transforms this into
     `π - 2 * ∫ x in 1..2, cos(n² x) / (x √(x - 1))`.
   - Splitting `[1, 2]` at `1 + δ` (`δ = 1 / n²`) and integrating by parts on `[1 + δ, 2]` gives
     `|∫ x in 1..2, cos(n² x) / (x √(x - 1))| ≤ 4 / n` and `|∬_{squareSet n} sin - π| ≤ 8 / n`,
     hence `→ π`.
3. **Fubini + trig-addition factorization**:
   `∬_{|x| ≤ n, |y| ≤ n} sin(x² + y²) = 8 * (∫ x in 0..n, sin(x²)) * (∫ y in 0..n, cos(y²))`,
   yielding `lim_{n → ∞} (∫_0^n sin(x²)) (∫_0^n cos(y²)) = π / 8`.
4. **Sign-change counterexample to Problem 4166**: `diskSet` and `squareSet` are both compact
   exhaustions of `Set.univ` with different limits (`0 ≠ π`), so `sin(x² + y²)` is not
   Lebesgue `Integrable` on `ℝ²`.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter intervalIntegral
open scoped Real

/-- Disk exhaustion domain `diskSet n = {(x, y) | x² + y² ≤ 2π n}`. -/
public abbrev diskSet (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 2 * Real.pi * n}

/-- Square exhaustion domain `squareSet n = {(x, y) | |x| ≤ n ∧ |y| ≤ n}`. -/
public abbrev squareSet (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ)}

namespace Problem4167

/-! ### Measure-Zero Lines, Reflections, and Radial Primitive -/

private lemma squareSet_eq_prod (a : ℝ) :
    {p : ℝ × ℝ | |p.1| ≤ a ∧ |p.2| ≤ a} = Set.Icc (-a) a ×ˢ Set.Icc (-a) a := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]

private lemma measure_fst_eq_zero (c : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.1 = c} = 0 := by
  have heq : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [heq]
  change (volume.prod volume) (({c} : Set ℝ) ×ˢ Set.univ) = 0
  rw [Measure.prod_prod, measure_singleton, zero_mul]

private lemma measure_snd_eq_zero (c : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.2 = c} = 0 := by
  have heq : {p : ℝ × ℝ | p.2 = c} = Set.univ ×ˢ ({c} : Set ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  rw [heq]
  change (volume.prod volume) (Set.univ ×ˢ ({c} : Set ℝ)) = 0
  rw [Measure.prod_prod, measure_singleton, mul_zero]

private lemma measure_diag_eq_zero : (volume : Measure (ℝ × ℝ)) {p | p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  change (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0
  rw [Measure.prod_apply hm]
  simp [measure_singleton]

private lemma aeDisjoint_of_subset_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t N : Set α} (hsub : s ∩ t ⊆ N) (hN : μ N = 0) : AEDisjoint μ s t :=
  measure_mono_null hsub hN

private lemma continuous_sin_sq : Continuous (fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2)) :=
  Real.continuous_sin.comp (by fun_prop)

private lemma integrableOn_sin_sq_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2)) K :=
  continuous_sin_sq.continuousOn.integrableOn_compact hK

private lemma radial_sin_sq_integral (R : ℝ) :
    ∫ r in (0 : ℝ)..R, r * Real.sin (r ^ 2) = (1 - Real.cos (R ^ 2)) / 2 := by
  let F : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * Real.cos (r ^ 2)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (r * Real.sin (r ^ 2)) r := by
    intro r _
    exact ((hasDerivAt_pow 2 r).cos.const_mul (-(1 / 2 : ℝ))).congr_deriv (by norm_num; ring)
  have hint : IntervalIntegrable (fun r : ℝ => r * Real.sin (r ^ 2)) volume 0 R :=
    (by fun_prop : Continuous fun r : ℝ => r * Real.sin (r ^ 2)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  norm_num
  ring

/-! ### Step 1: Polar Coordinate Evaluation of `diskSet n` -/

private lemma integral_ball_sq_eq {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}, Real.sin (p.1 ^ 2 + p.2 ^ 2) =
      Real.pi * (1 - Real.cos (R ^ 2)) := by
  let D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}
  let f : ℝ × ℝ → ℝ := fun p => Real.sin (p.1 ^ 2 + p.2 ^ 2)
  have hD_meas : MeasurableSet D :=
    (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
      continuous_const).measurableSet
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hD0 : D = {(0 : ℝ × ℝ)} := by
      ext ⟨x, y⟩
      simp only [D, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_zero,
        Prod.snd_zero]
      constructor
      · intro h
        have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    have hzero : ∫ p in D, f p = 0 := by
      rw [hD0, Measure.restrict_eq_zero.mpr (measure_singleton _), integral_zero_measure]
    rw [hzero]
    simp
  · let B : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioo
    have hB_sub : B ⊆ polarCoord.target := by
      rw [polarCoord_target]
      exact Set.prod_mono (fun _ hx => hx.1) Subset.rfl
    have h_pol : ∫ p in D, f p = ∫ q in B, q.1 * Real.sin (q.1 ^ 2) := by
      rw [← MeasureTheory.integral_indicator hD_meas, ← integral_comp_polarCoord_symm]
      have hcongr : ∀ q ∈ polarCoord.target,
          q.1 • D.indicator f (polarCoord.symm q) =
            B.indicator (fun q => q.1 * Real.sin (q.1 ^ 2)) q := by
        rintro ⟨r, θ⟩ hrt
        rw [polarCoord_target, Set.mem_prod] at hrt
        have hr_pos : 0 < r := hrt.1
        have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc
            (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
                r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        have hmem_iff : polarCoord.symm (r, θ) ∈ D ↔ (r, θ) ∈ B := by
          simp only [D, B, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod, hsq,
            Set.mem_Ioc, hr_pos, true_and, hrt.2, and_true]
          exact sq_le_sq₀ hr_pos.le hR
        by_cases hmem : (r, θ) ∈ B
        · have hmemD : polarCoord.symm (r, θ) ∈ D := hmem_iff.mpr hmem
          rw [Set.indicator_of_mem hmemD, Set.indicator_of_mem hmem, smul_eq_mul]
          dsimp only [f]
          rw [polarCoord_symm_apply]
          dsimp only
          rw [hsq]
        · have hnotD : polarCoord.symm (r, θ) ∉ D := fun hm => hmem (hmem_iff.mp hm)
          rw [Set.indicator_of_notMem hnotD, Set.indicator_of_notMem hmem, smul_zero]
      rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
        setIntegral_indicator hB_meas, Set.inter_eq_right.mpr hB_sub]
    have hprod_mul : ∫ q in B, q.1 * Real.sin (q.1 ^ 2) =
        (∫ r in Set.Ioc (0 : ℝ) R, r * Real.sin (r ^ 2)) *
          ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      have hcongr : (fun q : ℝ × ℝ => q.1 * Real.sin (q.1 ^ 2)) =
          fun q => (q.1 * Real.sin (q.1 ^ 2)) * (1 : ℝ) := by
        ext q
        ring
      rw [hcongr]
      exact setIntegral_prod_mul (μ := volume) (ν := volume)
        (fun r => r * Real.sin (r ^ 2)) (fun _ => (1 : ℝ))
        (Set.Ioc 0 R) (Set.Ioo (-Real.pi) Real.pi)
    have hr_int : ∫ r in Set.Ioc (0 : ℝ) R, r * Real.sin (r ^ 2) =
        (1 - Real.cos (R ^ 2)) / 2 := by
      rw [← intervalIntegral.integral_of_le hR, radial_sin_sq_integral]
    have hθ_int : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [h_pol, hprod_mul, hr_int, hθ_int]
    ring

/-! ### Step 2: Eight-Fold Square Symmetry and Polar Octant Integral -/

private def octant (a : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1}

private lemma integral_square_eq_eight_mul_octant {a : ℝ} (_ha : 0 ≤ a) :
    ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, Real.sin (p.1 ^ 2 + p.2 ^ 2) =
      8 * ∫ p in octant a, Real.sin (p.1 ^ 2 + p.2 ^ 2) := by
  let f : ℝ × ℝ → ℝ := fun p => Real.sin (p.1 ^ 2 + p.2 ^ 2)
  let Q1 : Set (ℝ × ℝ) := Set.Icc 0 a ×ˢ Set.Icc (-a) a
  let Q2 : Set (ℝ × ℝ) := Set.Icc (-a) 0 ×ˢ Set.Icc (-a) a
  let R1 : Set (ℝ × ℝ) := Set.Icc 0 a ×ˢ Set.Icc 0 a
  let R2 : Set (ℝ × ℝ) := Set.Icc 0 a ×ˢ Set.Icc (-a) 0
  let oct2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ a ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2}
  have hQ_split : Set.Icc (-a) a ×ˢ Set.Icc (-a) a = Q1 ∪ Q2 := by
    ext ⟨x, y⟩
    simp only [Q1, Q2, Set.mem_union, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hy⟩
      rcases le_total 0 x with hx | hx
      · exact Or.inl ⟨⟨hx, hx2⟩, hy⟩
      · exact Or.inr ⟨⟨hx1, hx⟩, hy⟩
    · rintro (⟨⟨hx1, hx2⟩, hy⟩ | ⟨⟨hx1, hx2⟩, hy⟩)
      · exact ⟨⟨by linarith, hx2⟩, hy⟩
      · exact ⟨⟨hx1, by linarith⟩, hy⟩
  have hQ_disj : AEDisjoint volume Q1 Q2 := by
    refine aeDisjoint_of_subset_null (N := {p : ℝ × ℝ | p.1 = 0}) ?_ (measure_fst_eq_zero 0)
    rintro ⟨x, y⟩ ⟨hx1, hx2⟩
    exact le_antisymm hx2.1.2 hx1.1.1
  have hQ_refl : ∫ p in Q2, f p = ∫ p in Q1, f p := by
    let eX : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)
    have hmpX : MeasurePreserving eX volume volume :=
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    have heX : ∀ x y : ℝ, eX (x, y) = (-x, y) := fun _ _ => rfl
    have hpreX : eX ⁻¹' Q1 = Q2 := by
      ext ⟨x, y⟩
      rw [Set.mem_preimage, heX]
      simp only [Q1, Q2, Set.mem_prod, Set.mem_Icc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
    have hfX : ∀ p, f (eX p) = f p := fun ⟨x, y⟩ => by
      rw [heX]
      dsimp only [f]
      rw [neg_sq]
    rw [← hpreX]
    have hst := hmpX.setIntegral_preimage_emb eX.measurableEmbedding f Q1
    simpa only [hfX] using hst
  have hstep1 : ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, f p = 2 * ∫ p in Q1, f p := by
    rw [hQ_split, setIntegral_union₀ hQ_disj
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      (integrableOn_sin_sq_compact (isCompact_Icc.prod isCompact_Icc))
      (integrableOn_sin_sq_compact (isCompact_Icc.prod isCompact_Icc)), hQ_refl]
    ring
  have hR_split : Q1 = R1 ∪ R2 := by
    ext ⟨x, y⟩
    simp only [Q1, R1, R2, Set.mem_union, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨hx, hy1, hy2⟩
      rcases le_total 0 y with hy | hy
      · exact Or.inl ⟨hx, hy, hy2⟩
      · exact Or.inr ⟨hx, hy1, hy⟩
    · rintro (⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩)
      · exact ⟨hx, by linarith, hy2⟩
      · exact ⟨hx, hy1, by linarith⟩
  have hR_disj : AEDisjoint volume R1 R2 := by
    refine aeDisjoint_of_subset_null (N := {p : ℝ × ℝ | p.2 = 0}) ?_ (measure_snd_eq_zero 0)
    rintro ⟨x, y⟩ ⟨hy1, hy2⟩
    exact le_antisymm hy2.2.2 hy1.2.1
  have hR_refl : ∫ p in R2, f p = ∫ p in R1, f p := by
    let eY : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)
    have hmpY : MeasurePreserving eY volume volume :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have heY : ∀ x y : ℝ, eY (x, y) = (x, -y) := fun _ _ => rfl
    have hpreY : eY ⁻¹' R1 = R2 := by
      ext ⟨x, y⟩
      rw [Set.mem_preimage, heY]
      simp only [R1, R2, Set.mem_prod, Set.mem_Icc]
      constructor <;> rintro ⟨hx, h1, h2⟩ <;> exact ⟨hx, by linarith, by linarith⟩
    have hfY : ∀ p, f (eY p) = f p := fun ⟨x, y⟩ => by
      rw [heY]
      dsimp only [f]
      rw [neg_sq]
    rw [← hpreY]
    have hst := hmpY.setIntegral_preimage_emb eY.measurableEmbedding f R1
    simpa only [hfY] using hst
  have hstep2 : ∫ p in Q1, f p = 2 * ∫ p in R1, f p := by
    rw [hR_split, setIntegral_union₀ hR_disj
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      (integrableOn_sin_sq_compact (isCompact_Icc.prod isCompact_Icc))
      (integrableOn_sin_sq_compact (isCompact_Icc.prod isCompact_Icc)), hR_refl]
    ring
  have hO_split : R1 = octant a ∪ oct2 := by
    ext ⟨x, y⟩
    simp only [R1, octant, oct2, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      rcases le_total y x with hyx | hxy
      · exact Or.inl ⟨hx1, hx2, hy1, hyx⟩
      · exact Or.inr ⟨hy1, hy2, hx1, hxy⟩
    · rintro (⟨hx1, hx2, hy1, hyx⟩ | ⟨hy1, hy2, hx1, hxy⟩)
      · exact ⟨⟨hx1, hx2⟩, hy1, hyx.trans hx2⟩
      · exact ⟨⟨hx1, hxy.trans hy2⟩, hy1, hy2⟩
  have hO_disj : AEDisjoint volume (octant a) oct2 := by
    refine aeDisjoint_of_subset_null (N := {p : ℝ × ℝ | p.1 = p.2}) ?_ measure_diag_eq_zero
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    exact le_antisymm h2.2.2.2 h1.2.2.2
  have hO_swap : ∫ p in oct2, f p = ∫ p in octant a, f p := by
    let eS : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodComm
    have hmpS : MeasurePreserving eS volume volume := Measure.measurePreserving_swap
    have heS : ∀ x y : ℝ, eS (x, y) = (y, x) := fun _ _ => rfl
    have hpreS : eS ⁻¹' octant a = oct2 := by
      ext ⟨x, y⟩
      rfl
    have hfS : ∀ p, f (eS p) = f p := fun ⟨x, y⟩ => by
      rw [heS]
      dsimp only [f]
      rw [add_comm]
    rw [← hpreS]
    have hst := hmpS.setIntegral_preimage_emb eS.measurableEmbedding f (octant a)
    simpa only [hfS] using hst
  have hoct2_comp : IsCompact oct2 := by
    have hcl : IsClosed oct2 := by
      simp only [oct2, Set.ofPred_and]
      exact (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_const).inter
          ((isClosed_le continuous_const continuous_fst).inter
            (isClosed_le continuous_fst continuous_snd)))
    refine ((isCompact_Icc (a := 0) (b := a)).prod
      (isCompact_Icc (a := 0) (b := a))).of_isClosed_subset hcl ?_
    rintro ⟨x, y⟩ ⟨hy1, hy2, hx1, hxy⟩
    exact ⟨⟨hx1, hxy.trans hy2⟩, hy1, hy2⟩
  have hoct_comp : IsCompact (octant a) := by
    have hcl : IsClosed (octant a) := by
      simp only [octant, Set.ofPred_and]
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd continuous_fst)))
    refine ((isCompact_Icc (a := 0) (b := a)).prod
      (isCompact_Icc (a := 0) (b := a))).of_isClosed_subset hcl ?_
    rintro ⟨x, y⟩ ⟨hx1, hx2, hy1, hyx⟩
    exact ⟨⟨hx1, hx2⟩, hy1, hyx.trans hx2⟩
  have hstep3 : ∫ p in R1, f p = 2 * ∫ p in octant a, f p := by
    rw [hO_split, setIntegral_union₀ hO_disj hoct2_comp.measurableSet.nullMeasurableSet
      (integrableOn_sin_sq_compact hoct_comp) (integrableOn_sin_sq_compact hoct2_comp), hO_swap]
    ring
  rw [hstep1, hstep2, hstep3]
  ring

private lemma cos_pi_div_four_le_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    Real.sqrt 2 / 2 ≤ Real.cos θ := by
  rw [← Real.cos_pi_div_four]
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · exact le_rfl
  · exact (Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos]) hlt).le

private lemma sin_le_cos_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    Real.sin θ ≤ Real.cos θ := by
  rw [← Real.cos_pi_div_two_sub θ]
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    rw [this]
  · exact (Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.1, Real.pi_pos])
      (by linarith)).le

private lemma cos_pos_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma mem_Icc_pi_div_four_of_trig {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hcos : 0 ≤ Real.cos θ) (hsin : 0 ≤ Real.sin θ) (hle : Real.sin θ ≤ Real.cos θ) :
    θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := by
  have hθ0 : 0 ≤ θ := by
    by_contra hlt
    push Not at hlt
    exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ.1).not_ge hsin
  have hθ2 : θ ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hθ.2, Real.pi_pos])).not_ge hcos
  refine ⟨hθ0, ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt : Real.pi / 2 - θ < θ := by linarith
  have hcos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hlt
  rw [Real.cos_pi_div_two_sub] at hcos_lt
  linarith

private lemma integral_octant_eq_polar {a : ℝ} (ha : 0 < a) :
    8 * ∫ p in octant a, Real.sin (p.1 ^ 2 + p.2 ^ 2) =
      Real.pi - 4 * ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.cos (a ^ 2 / Real.cos θ ^ 2) := by
  let f : ℝ × ℝ → ℝ := fun p => Real.sin (p.1 ^ 2 + p.2 ^ 2)
  let B : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) ∧ 0 < q.1 ∧ q.1 * Real.cos q.2 ≤ a}
  let Bs : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) ∧ 0 < p.2 ∧ p.2 * Real.cos p.1 ≤ a}
  have hB_meas : MeasurableSet B := by
    have heq : B = {q : ℝ × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)} ∩
        ({q : ℝ × ℝ | 0 < q.1} ∩ {q : ℝ × ℝ | q.1 * Real.cos q.2 ≤ a}) := by
      ext ⟨r, θ⟩
      simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [heq]
    refine (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_Ioi.preimage measurable_fst).inter ?_)
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hBs_meas : MeasurableSet Bs := by
    have heq : Bs = (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) ⁻¹' B := by
      ext ⟨θ, r⟩
      rfl
    rw [heq]
    exact hB_meas.preimage MeasurableEquiv.prodComm.measurable
  have hoct_meas : MeasurableSet (octant a) := by
    have hcl : IsClosed (octant a) := by
      simp only [octant, Set.ofPred_and]
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd continuous_fst)))
    exact hcl.measurableSet
  have hB_sub : B ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hθ, hr, _⟩
    rw [polarCoord_target, Set.mem_prod]
    exact ⟨hr, ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩⟩
  have hB_bound : B ⊆ Set.Icc (0 : ℝ) (2 * a) ×ˢ Set.Icc (0 : ℝ) (Real.pi / 4) := by
    rintro ⟨r, θ⟩ ⟨hθ, hr, hrc⟩
    have hθ_icc : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hθ.1.le, hθ.2.le⟩
    have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith [cos_pi_div_four_le_of_mem_Icc hθ_icc]
    have hr_le : r ≤ 2 * a := by
      have : r * (1 / 2 : ℝ) ≤ r * Real.cos θ :=
        mul_le_mul_of_nonneg_left hcos_lb hr.le
      linarith
    exact ⟨⟨hr.le, hr_le⟩, hθ_icc⟩
  have hB_int : IntegrableOn (fun q : ℝ × ℝ => q.1 * Real.sin (q.1 ^ 2)) B := by
    refine IntegrableOn.mono_set ?_ hB_bound
    exact (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 * Real.sin (q.1 ^ 2)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h_pol : ∫ p in octant a, f p = ∫ q in B, q.1 * Real.sin (q.1 ^ 2) := by
    rw [← MeasureTheory.integral_indicator hoct_meas, ← integral_comp_polarCoord_symm]
    have hnull : (volume : Measure (ℝ × ℝ)) ({q | q.2 = 0} ∪ {q | q.2 = Real.pi / 4}) = 0 :=
      measure_union_null (measure_snd_eq_zero 0) (measure_snd_eq_zero (Real.pi / 4))
    have hcongr_ae :
        (fun q : ℝ × ℝ => q.1 • (octant a).indicator f (polarCoord.symm q)) =ᵐ[volume.restrict
          polarCoord.target]
          fun q => B.indicator (fun q => q.1 * Real.sin (q.1 ^ 2)) q := by
      have hmem : ∀ᵐ q ∂volume.restrict polarCoord.target, q ∈ polarCoord.target :=
        ae_restrict_mem polarCoord.open_target.measurableSet
      have hnot_line : ∀ᵐ q ∂volume.restrict polarCoord.target,
          q ∉ ({q : ℝ × ℝ | q.2 = 0} ∪ {q | q.2 = Real.pi / 4}) :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)
      filter_upwards [hmem, hnot_line] with ⟨r, θ⟩ hrt hline
      rw [polarCoord_target, Set.mem_prod] at hrt
      have hr_pos : 0 < r := hrt.1
      have hθ0 : θ ≠ 0 := fun h => hline (Or.inl h)
      have hθ4 : θ ≠ Real.pi / 4 := fun h => hline (Or.inr h)
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
              r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmem_iff : polarCoord.symm (r, θ) ∈ octant a ↔ (r, θ) ∈ B := by
        constructor
        · rintro ⟨hx0, hxa, hy0, hyx⟩
          simp only [polarCoord_symm_apply] at hx0 hxa hy0 hyx
          have hc0 : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hx0 hr_pos
          have hs0 : 0 ≤ Real.sin θ := nonneg_of_mul_nonneg_right hy0 hr_pos
          have hsc : Real.sin θ ≤ Real.cos θ := by
            nlinarith
          have hθ_icc := mem_Icc_pi_div_four_of_trig hrt.2 hc0 hs0 hsc
          have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) :=
            ⟨lt_of_le_of_ne hθ_icc.1 hθ0.symm, lt_of_le_of_ne hθ_icc.2 hθ4⟩
          exact ⟨hθ_oo, hr_pos, hxa⟩
        · rintro ⟨hθ_oo, _, hxa⟩
          have hθ_icc : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hθ_oo.1.le, hθ_oo.2.le⟩
          have hc_pos := cos_pos_of_mem_Icc hθ_icc
          have hs_nn : 0 ≤ Real.sin θ :=
            (Real.sin_pos_of_pos_of_lt_pi hθ_oo.1 (by linarith [hθ_oo.2, Real.pi_pos])).le
          have hsc := sin_le_cos_of_mem_Icc hθ_icc
          simp only [octant, polarCoord_symm_apply, Set.mem_ofPred_eq]
          refine ⟨mul_nonneg hr_pos.le hc_pos.le, hxa, mul_nonneg hr_pos.le hs_nn, ?_⟩
          exact mul_le_mul_of_nonneg_left hsc hr_pos.le
      by_cases hmemB : (r, θ) ∈ B
      · have hmemO : polarCoord.symm (r, θ) ∈ octant a := hmem_iff.mpr hmemB
        rw [Set.indicator_of_mem hmemO, Set.indicator_of_mem hmemB, smul_eq_mul]
        dsimp only [f]
        rw [polarCoord_symm_apply]
        dsimp only
        rw [hsq]
      · have hnotO : polarCoord.symm (r, θ) ∉ octant a := fun hm => hmemB (hmem_iff.mp hm)
        rw [Set.indicator_of_notMem hnotO, Set.indicator_of_notMem hmemB, smul_zero]
    rw [MeasureTheory.integral_congr_ae hcongr_ae, setIntegral_indicator hB_meas,
      Set.inter_eq_right.mpr hB_sub]
  have hswap : ∫ q in B, q.1 * Real.sin (q.1 ^ 2) = ∫ p in Bs, p.2 * Real.sin (p.2 ^ 2) := by
    let eS : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodComm
    have hpre : eS ⁻¹' B = Bs := by
      ext ⟨θ, r⟩
      rfl
    have hmp : MeasurePreserving eS volume volume := Measure.measurePreserving_swap
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb eS.measurableEmbedding
      (fun q : ℝ × ℝ => q.1 * Real.sin (q.1 ^ 2)) B).symm
  have hBs_int : Integrable (Bs.indicator (fun p : ℝ × ℝ => p.2 * Real.sin (p.2 ^ 2))) := by
    rw [integrable_indicator_iff hBs_meas]
    let eS : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodComm
    have hpre : eS ⁻¹' B = Bs := rfl
    rw [← hpre]
    have hmp : MeasurePreserving eS volume volume := Measure.measurePreserving_swap
    exact ((hmp.integrableOn_comp_preimage eS.measurableEmbedding
      (f := fun q : ℝ × ℝ => q.1 * Real.sin (q.1 ^ 2)) (s := B)).mpr hB_int).congr_fun
      (fun _ _ => rfl) (hB_meas.preimage eS.measurable)
  have hfub : ∫ p in Bs, p.2 * Real.sin (p.2 ^ 2) =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 4), (1 - Real.cos (a ^ 2 / Real.cos θ ^ 2)) / 2 := by
    rw [← MeasureTheory.integral_indicator hBs_meas,
      show (∫ p, Bs.indicator (fun p : ℝ × ℝ => p.2 * Real.sin (p.2 ^ 2)) p) =
        ∫ θ, ∫ r, Bs.indicator (fun p : ℝ × ℝ => p.2 * Real.sin (p.2 ^ 2)) (θ, r) from
        MeasureTheory.integral_prod _ hBs_int]
    have h_inner : (fun θ : ℝ =>
        ∫ r, Bs.indicator (fun p : ℝ × ℝ => p.2 * Real.sin (p.2 ^ 2)) (θ, r)) =
        (Set.Ioo (0 : ℝ) (Real.pi / 4)).indicator
          (fun θ => (1 - Real.cos (a ^ 2 / Real.cos θ ^ 2)) / 2) := by
      ext θ
      by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)
      · rw [Set.indicator_of_mem hθ]
        have hc : 0 < Real.cos θ := cos_pos_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩
        have hind : (fun r : ℝ =>
            Bs.indicator (fun p : ℝ × ℝ => p.2 * Real.sin (p.2 ^ 2)) (θ, r)) =
            (Set.Ioc (0 : ℝ) (a / Real.cos θ)).indicator (fun r => r * Real.sin (r ^ 2)) := by
          ext r
          by_cases hr : r ∈ Set.Ioc (0 : ℝ) (a / Real.cos θ)
          · have hmem : (θ, r) ∈ Bs := ⟨hθ, hr.1, (le_div_iff₀ hc).mp hr.2⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr]
          · have hnot : (θ, r) ∉ Bs := fun hm => hr ⟨hm.2.1, (le_div_iff₀ hc).mpr hm.2.2⟩
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
        rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (div_pos ha hc).le, radial_sin_sq_integral, div_pow]
      · rw [Set.indicator_of_notMem hθ]
        have h0 : (fun r : ℝ =>
            Bs.indicator (fun p : ℝ × ℝ => p.2 * Real.sin (p.2 ^ 2)) (θ, r)) =
            fun _ => (0 : ℝ) := by
          ext r
          exact Set.indicator_of_notMem (fun (hm : (θ, r) ∈ Bs) => hθ hm.1) _
        rw [h0, MeasureTheory.integral_zero]
    rw [h_inner, MeasureTheory.integral_indicator measurableSet_Ioo]
  have hpi4_nn : 0 ≤ Real.pi / 4 := div_nonneg Real.pi_pos.le (by norm_num)
  have hθ_int :
      (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 4), (1 - Real.cos (a ^ 2 / Real.cos θ ^ 2)) / 2) =
        Real.pi / 8 - (1 / 2 : ℝ) *
          ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.cos (a ^ 2 / Real.cos θ ^ 2) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hpi4_nn]
    have hsplit : (fun θ : ℝ => (1 - Real.cos (a ^ 2 / Real.cos θ ^ 2)) / 2) =
        fun θ => (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (a ^ 2 / Real.cos θ ^ 2) := by
      ext θ
      ring
    rw [hsplit]
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 (Real.pi / 4) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (a ^ 2 / Real.cos θ ^ 2))
        volume 0 (Real.pi / 4) := by
      have hcont : ContinuousOn (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (a ^ 2 / Real.cos θ ^ 2))
          (Set.Icc (0 : ℝ) (Real.pi / 4)) := by
        refine continuousOn_const.mul (Real.continuous_cos.comp_continuousOn ?_)
        refine continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn (fun θ hθ => ?_)
        exact pow_ne_zero 2 (cos_pos_of_mem_Icc hθ).ne'
      exact hcont.intervalIntegrable_of_Icc hpi4_nn
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, intervalIntegral.integral_const_mul]
    ring
  rw [h_pol, hswap, hfub, hθ_int]
  ring

/-! ### Step 3: Change of Variables `x = 1 / cos² θ` and Quantitative IBP Bound -/

private lemma integral_cos_div_cos_sq_eq (a : ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.cos (a / Real.cos θ ^ 2) =
      (1 / 2 : ℝ) * ∫ x in (1 : ℝ)..2, Real.cos (a * x) / (x * Real.sqrt (x - 1)) := by
  let φ : ℝ → ℝ := fun θ => (Real.cos θ ^ 2)⁻¹
  let φ' : ℝ → ℝ := fun θ => 2 * Real.cos θ * Real.sin θ / Real.cos θ ^ 4
  let g : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (Real.cos (a * x) / (x * Real.sqrt (x - 1)))
  have hpi4_nn : 0 ≤ Real.pi / 4 := div_nonneg Real.pi_pos.le (by norm_num)
  have hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) (Real.pi / 4)) := by
    rw [Set.uIcc_of_le hpi4_nn]
    exact (Real.continuous_cos.pow 2).continuousOn.inv₀
      (fun θ hθ => pow_ne_zero 2 (cos_pos_of_mem_Icc hθ).ne')
  have hderiv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 4)) (max (0 : ℝ) (Real.pi / 4)),
      HasDerivAt φ (φ' θ) θ := by
    intro θ hθ
    rw [min_eq_left hpi4_nn, max_eq_right hpi4_nn] at hθ
    have hc := (cos_pos_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩).ne'
    have hcos_sq : HasDerivAt (fun t => Real.cos t ^ 2)
        (2 * Real.cos θ ^ (2 - 1) * (-Real.sin θ)) θ := (Real.hasDerivAt_cos θ).pow 2
    convert hcos_sq.inv (pow_ne_zero 2 hc) using 1
    dsimp only [φ']
    ring
  have hnn : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 4)) (max (0 : ℝ) (Real.pi / 4)),
      0 ≤ φ' θ := by
    intro θ hθ
    rw [min_eq_left hpi4_nn, max_eq_right hpi4_nn] at hθ
    have h1 := cos_pos_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩
    have h2 := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    dsimp only [φ']
    positivity
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g) hφ_cont hderiv hnn
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφpi4 : φ (Real.pi / 4) = 2 := by
    dsimp only [φ]
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hφ0, hφpi4] at hsub
  have hcongr : ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 4),
      Real.cos (a / Real.cos θ ^ 2) = φ' θ • (g ∘ φ) θ := by
    intro θ hθ
    have hc := cos_pos_of_mem_Icc ⟨hθ.1.le, hθ.2⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsqrt : Real.sqrt (φ θ - 1) = Real.sin θ / Real.cos θ := by
      have hid : φ θ - 1 = (Real.sin θ / Real.cos θ) ^ 2 := by
        dsimp only [φ]
        have hsc := Real.cos_sq_add_sin_sq θ
        field_simp [hc.ne']
        linarith
      rw [hid, Real.sqrt_sq (div_nonneg hs.le hc.le)]
    dsimp only [Function.comp_apply, smul_eq_mul, g, φ']
    rw [hsqrt]
    dsimp only [φ]
    rw [← div_eq_mul_inv a (Real.cos θ ^ 2)]
    field_simp [hc.ne', hs.ne']
  rw [intervalIntegral.integral_of_le hpi4_nn,
    setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le hpi4_nn, hsub]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_cos_subst (a : ℝ) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun x : ℝ => Real.cos (a * x) / (x * Real.sqrt (x - 1))) volume s t := by
  have h0 : IntervalIntegrable (fun w : ℝ => w ^ (-(1 / 2 : ℝ))) volume (s - 1) (t - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrpow : IntervalIntegrable (fun x : ℝ => (x - 1) ^ (-(1 / 2 : ℝ))) volume s t := by
    simpa only [Function.comp_def, sub_add_cancel] using h0.comp_sub_right 1
  have hmeas : Measurable (fun x : ℝ => Real.cos (a * x) / (x * Real.sqrt (x - 1))) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.div
      (measurable_id.mul (measurable_id.sub_const 1).sqrt)
  refine hrpow.mono_fun hmeas.aestronglyMeasurable.restrict ?_
  rw [Set.uIoc_of_le hst]
  refine (ae_restrict_mem measurableSet_Ioc).mono (fun x hx => ?_)
  have hx1 : 1 < x := lt_of_le_of_lt hs hx.1
  have hx0 : 0 < x := by linarith
  have hx_sub : 0 < x - 1 := by linarith
  have hsq_pos : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr hx_sub
  have hden : Real.sqrt (x - 1) ≤ x * Real.sqrt (x - 1) :=
    le_mul_of_one_le_left hsq_pos.le (by linarith)
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx0 hsq_pos),
    Real.norm_of_nonneg (Real.rpow_nonneg hx_sub.le _), Real.rpow_neg hx_sub.le,
    ← Real.sqrt_eq_rpow]
  calc
    |Real.cos (a * x)| / (x * Real.sqrt (x - 1))
        ≤ 1 / (x * Real.sqrt (x - 1)) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (mul_pos hx0 hsq_pos).le
    _ ≤ (Real.sqrt (x - 1))⁻¹ := by
          rw [← one_div]
          exact one_div_le_one_div_of_le hsq_pos hden

private lemma abs_integral_cos_subst_head {n : ℕ} (hn : 1 ≤ n) :
    |∫ x in (1 : ℝ)..(1 + 1 / (n : ℝ) ^ 2),
      Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| ≤ 2 / (n : ℝ) := by
  let N : ℝ := (n : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN_pos : 0 < N := by linarith
  let δ : ℝ := 1 / N ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    nlinarith
  have h1d : 1 ≤ 1 + δ := by linarith
  have hnorm : |∫ x in (1 : ℝ)..(1 + δ),
      Real.cos (N ^ 2 * x) / (x * Real.sqrt (x - 1))| ≤
      ∫ x in (1 : ℝ)..(1 + δ), ‖Real.cos (N ^ 2 * x) / (x * Real.sqrt (x - 1))‖ := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun x : ℝ => Real.cos (N ^ 2 * x) / (x * Real.sqrt (x - 1))) h1d
  have hf_int : IntervalIntegrable (fun x : ℝ => Real.cos (N ^ 2 * x) / (x * Real.sqrt (x - 1)))
      volume 1 (1 + δ) :=
    intervalIntegrable_cos_subst (N ^ 2) le_rfl h1d
  have h0 : IntervalIntegrable (fun w : ℝ => w ^ (-(1 / 2 : ℝ))) volume (1 - 1) (1 + δ - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrpow_int : IntervalIntegrable (fun x : ℝ => (x - 1) ^ (-(1 / 2 : ℝ))) volume 1 (1 + δ) := by
    simpa only [Function.comp_def, sub_add_cancel] using h0.comp_sub_right 1
  have hmono : ∫ x in (1 : ℝ)..(1 + δ), ‖Real.cos (N ^ 2 * x) / (x * Real.sqrt (x - 1))‖ ≤
      ∫ x in (1 : ℝ)..(1 + δ), (x - 1) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on h1d hf_int.norm hrpow_int (fun x hx => ?_)
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · norm_num
    · have hx_sub : 0 < x - 1 := by linarith
      have hsq_pos : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr hx_sub
      have hden : Real.sqrt (x - 1) ≤ x * Real.sqrt (x - 1) :=
        le_mul_of_one_le_left hsq_pos.le hx1.le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by linarith) hsq_pos),
        Real.rpow_neg hx_sub.le, ← Real.sqrt_eq_rpow]
      calc
        |Real.cos (N ^ 2 * x)| / (x * Real.sqrt (x - 1))
            ≤ 1 / (x * Real.sqrt (x - 1)) :=
              div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (mul_pos (by linarith) hsq_pos).le
        _ ≤ (Real.sqrt (x - 1))⁻¹ := by
              rw [← one_div]
              exact one_div_le_one_div_of_le hsq_pos hden
  have hrpow_val : ∫ x in (1 : ℝ)..(1 + δ), (x - 1) ^ (-(1 / 2 : ℝ)) = 2 / N := by
    have hsub : ∫ x in (1 : ℝ)..(1 + δ), (x - 1) ^ (-(1 / 2 : ℝ)) =
        ∫ u in (0 : ℝ)..δ, u ^ (-(1 / 2 : ℝ)) := by
      have hc := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) 1 (a := 1) (b := 1 + δ)
      simpa only [sub_self, add_sub_cancel_left] using hc
    rw [hsub, integral_rpow (Or.inl (by norm_num))]
    have h12 : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
    rw [h12, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
    have hsqrt_δ : Real.sqrt δ = 1 / N := by
      dsimp only [δ]
      rw [Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_sq hN_pos.le]
    rw [hsqrt_δ]
    ring
  linarith

private lemma abs_integral_cos_subst_tail {n : ℕ} (hn : 1 ≤ n) :
    |∫ x in (1 + 1 / (n : ℝ) ^ 2)..2,
      Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| ≤ 2 / (n : ℝ) := by
  let N : ℝ := (n : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN_pos : 0 < N := by linarith
  let δ : ℝ := 1 / N ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    nlinarith
  have h1d2 : 1 + δ ≤ 2 := by linarith
  let u : ℝ → ℝ := fun x => (x * Real.sqrt (x - 1))⁻¹
  let d : ℝ → ℝ := fun x => Real.sqrt (x - 1) + x / (2 * Real.sqrt (x - 1))
  let u' : ℝ → ℝ := fun x => -d x / (x * Real.sqrt (x - 1)) ^ 2
  let v : ℝ → ℝ := fun x => Real.sin (N ^ 2 * x) / N ^ 2
  have hx_info : ∀ x ∈ Set.Icc (1 + δ) 2, 1 < x ∧ 0 < x - 1 ∧ 0 < Real.sqrt (x - 1) := by
    intro x hx
    have hx1 : 1 < x := by linarith [hx.1]
    exact ⟨hx1, by linarith, Real.sqrt_pos.mpr (by linarith)⟩
  have hu_deriv : ∀ x ∈ Set.uIcc (1 + δ) 2, HasDerivAt u (u' x) x := by
    intro x hx
    rw [Set.uIcc_of_le h1d2] at hx
    rcases hx_info x hx with ⟨hx1, hsub, hsq⟩
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t - 1)) (1 / (2 * Real.sqrt (x - 1))) x :=
      h1.sqrt hsub.ne'
    have h3 : HasDerivAt (fun t : ℝ => t * Real.sqrt (t - 1))
        (1 * Real.sqrt (x - 1) + x * (1 / (2 * Real.sqrt (x - 1)))) x :=
      (hasDerivAt_id x).mul h2
    have h4 := h3.inv (mul_pos (by linarith) hsq).ne'
    convert h4 using 1
    dsimp only [u', d]
    ring
  have hu'_cont : ContinuousOn u' (Set.Icc (1 + δ) 2) := by
    refine ContinuousOn.div (ContinuousOn.neg ?_) ?_ (fun x hx => ?_)
    · refine (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.add ?_
      refine continuousOn_id.div ?_ (fun x hx => ?_)
      · exact (continuousOn_const.mul
          (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn)
      · exact (mul_pos (by norm_num) (hx_info x hx).2.2).ne'
    · exact ((continuous_id.mul
        (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))).pow 2).continuousOn
    · exact pow_ne_zero 2 (mul_pos (by linarith [(hx_info x hx).1]) (hx_info x hx).2.2).ne'
  have hu'_int : IntervalIntegrable u' volume (1 + δ) 2 := hu'_cont.intervalIntegrable_of_Icc h1d2
  have hv_deriv : ∀ x ∈ Set.uIcc (1 + δ) 2, HasDerivAt v (Real.cos (N ^ 2 * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => N ^ 2 * t) (N ^ 2 * 1) x :=
      (hasDerivAt_id x).const_mul (N ^ 2)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (N ^ 2 * t))
        (Real.cos (N ^ 2 * x) * (N ^ 2 * 1)) x := hlin.sin
    convert hsin.div_const (N ^ 2) using 1
    field_simp [hN_pos.ne']
  have hv'_int : IntervalIntegrable (fun x : ℝ => Real.cos (N ^ 2 * x)) volume (1 + δ) 2 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hcongr : (fun x : ℝ => Real.cos (N ^ 2 * x) / (x * Real.sqrt (x - 1))) =
      fun x => u x * Real.cos (N ^ 2 * x) := by
    ext x
    dsimp only [u]
    ring
  rw [hcongr, hibp]
  have hu'_nonpos : ∀ x ∈ Set.Icc (1 + δ) 2, u' x ≤ 0 := by
    intro x hx
    rcases hx_info x hx with ⟨hx1, _, hsq⟩
    have hd_pos : 0 < d x := by
      dsimp only [d]
      positivity
    dsimp only [u']
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_pos.le) (sq_nonneg _)
  have hu_nn : ∀ x ∈ Set.Icc (1 + δ) 2, 0 ≤ u x := fun x hx => by
    rcases hx_info x hx with ⟨hx1, _, hsq⟩
    dsimp only [u]
    positivity
  have hv_abs' : ∀ x : ℝ, |v x| ≤ 1 / N ^ 2 := fun x => by
    dsimp only [v]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hN_pos)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_pos_of_pos hN_pos).le
  have h1d2_mem : (1 + δ) ∈ Set.Icc (1 + δ) 2 := ⟨le_rfl, h1d2⟩
  have h2_mem : (2 : ℝ) ∈ Set.Icc (1 + δ) 2 := ⟨h1d2, le_rfl⟩
  have hrem : |∫ x in (1 + δ)..2, u' x * v x| ≤ (u (1 + δ) - u 2) / N ^ 2 := by
    have hnorm : |∫ x in (1 + δ)..2, u' x * v x| ≤ ∫ x in (1 + δ)..2, ‖u' x * v x‖ := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun x : ℝ => u' x * v x) h1d2
    have h_uv_int : IntervalIntegrable (fun x : ℝ => u' x * v x) volume (1 + δ) 2 :=
      hu'_int.mul_continuousOn ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).div_const (N ^ 2)).continuousOn
    have h_rhs_int : IntervalIntegrable (fun x : ℝ => (-u' x) * (1 / N ^ 2)) volume (1 + δ) 2 :=
      hu'_int.neg.mul_const (1 / N ^ 2)
    have hmono : ∫ x in (1 + δ)..2, ‖u' x * v x‖ ≤
        ∫ x in (1 + δ)..2, (-u' x) * (1 / N ^ 2) := by
      refine intervalIntegral.integral_mono_on h1d2 h_uv_int.norm h_rhs_int (fun x hx => ?_)
      have hu'_np := hu'_nonpos x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hu'_np]
      exact mul_le_mul_of_nonneg_left (hv_abs' x) (neg_nonneg.mpr hu'_np)
    have hftc : ∫ x in (1 + δ)..2, (-u' x) = u (1 + δ) - u 2 := by
      have hneg_deriv : ∀ x ∈ Set.uIcc (1 + δ) 2, HasDerivAt (fun t => -u t) (-u' x) x :=
        fun x hx => (hu_deriv x hx).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hneg_deriv hu'_int.neg]
      ring
    have hrhs_eq : ∫ x in (1 + δ)..2, (-u' x) * (1 / N ^ 2) = (u (1 + δ) - u 2) / N ^ 2 := by
      rw [intervalIntegral.integral_mul_const, hftc]
      ring
    linarith
  have ht1 : |u 2 * v 2| ≤ u 2 / N ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hu_nn 2 h2_mem)]
    calc
      u 2 * |v 2| ≤ u 2 * (1 / N ^ 2) := mul_le_mul_of_nonneg_left (hv_abs' 2) (hu_nn 2 h2_mem)
      _ = u 2 / N ^ 2 := by ring
  have ht2 : |u (1 + δ) * v (1 + δ)| ≤ u (1 + δ) / N ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hu_nn (1 + δ) h1d2_mem)]
    calc
      u (1 + δ) * |v (1 + δ)|
          ≤ u (1 + δ) * (1 / N ^ 2) :=
            mul_le_mul_of_nonneg_left (hv_abs' (1 + δ)) (hu_nn (1 + δ) h1d2_mem)
      _ = u (1 + δ) / N ^ 2 := by ring
  have htri : |u 2 * v 2 - u (1 + δ) * v (1 + δ) - ∫ x in (1 + δ)..2, u' x * v x| ≤
      2 * u (1 + δ) / N ^ 2 := by
    calc
      |u 2 * v 2 - u (1 + δ) * v (1 + δ) - ∫ x in (1 + δ)..2, u' x * v x|
          ≤ |u 2 * v 2 - u (1 + δ) * v (1 + δ)| + |∫ x in (1 + δ)..2, u' x * v x| :=
            abs_sub _ _
      _ ≤ |u 2 * v 2| + |u (1 + δ) * v (1 + δ)| + |∫ x in (1 + δ)..2, u' x * v x| :=
            add_le_add (abs_sub _ _) le_rfl
      _ ≤ u 2 / N ^ 2 + u (1 + δ) / N ^ 2 + (u (1 + δ) - u 2) / N ^ 2 :=
            add_le_add (add_le_add ht1 ht2) hrem
      _ = 2 * u (1 + δ) / N ^ 2 := by ring
  have hu_bound : u (1 + δ) ≤ N := by
    have hsq : Real.sqrt (1 + δ - 1) = 1 / N := by
      have hid : 1 + δ - 1 = (1 / N) ^ 2 := by
        dsimp only [δ]
        ring
      rw [hid, Real.sqrt_sq (by positivity)]
    dsimp only [u]
    rw [hsq]
    have hinv_eq : ((1 + δ) * (1 / N))⁻¹ = N / (1 + δ) := by
      field_simp [hN_pos.ne']
    rw [hinv_eq]
    exact div_le_self hN_pos.le (by linarith)
  calc
    |u 2 * v 2 - u (1 + δ) * v (1 + δ) - ∫ x in (1 + δ)..2, u' x * v x|
        ≤ 2 * u (1 + δ) / N ^ 2 := htri
    _ ≤ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 2 / N := by field_simp [hN_pos.ne']

end Problem4167

/-! ### Public Theorems: Disk Limit, Square Limit, and Quantitative Bounds -/

/-- Exact value of the disk integral in Demidovich Problem 4167:
for every `n : ℕ`, `∫ p in diskSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) = 0`. -/
public theorem integral_diskSet_problem4167 (n : ℕ) :
    ∫ p in diskSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) = 0 := by
  let R : ℝ := Real.sqrt (2 * Real.pi * n)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 2 * Real.pi * n := Real.sq_sqrt (by positivity)
  have heq : diskSet n = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := by
    simp only [diskSet, hR2]
  rw [heq, Problem4167.integral_ball_sq_eq hR, hR2]
  have hcos : Real.cos (2 * Real.pi * n) = 1 := by
    rw [mul_comm]
    exact Real.cos_nat_mul_two_pi n
  rw [hcos]
  ring

/-- Demidovich Problem 4167 (disk limit):
`Tendsto (fun n : ℕ => ∫ p in diskSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2)) atTop (nhds 0)`. -/
public theorem tendsto_diskSet_integral_problem4167 :
    Tendsto (fun n : ℕ => ∫ p in diskSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2)) atTop (nhds 0) := by
  simp_rw [integral_diskSet_problem4167]
  exact tendsto_const_nhds

/-- Polar octant reduction for `squareSet n` (`1 ≤ n`):
`∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) =`
`Real.pi - 4 * ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.cos ((n : ℝ) ^ 2 / Real.cos θ ^ 2)`. -/
public theorem integral_squareSet_eq_polar_problem4167 {n : ℕ} (hn : 1 ≤ n) :
    ∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) =
      Real.pi - 4 * ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.cos ((n : ℝ) ^ 2 / Real.cos θ ^ 2) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  change ∫ p in {p : ℝ × ℝ | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ)},
      Real.sin (p.1 ^ 2 + p.2 ^ 2) = _
  rw [Problem4167.squareSet_eq_prod, Problem4167.integral_square_eq_eight_mul_octant hpos.le,
    Problem4167.integral_octant_eq_polar hpos]

/-- Substitution identity `x = 1 / cos² θ`:
`∫ θ in (0 : ℝ)..(Real.pi / 4), Real.cos (a / Real.cos θ ^ 2) =`
`(1 / 2 : ℝ) * ∫ x in (1 : ℝ)..2, Real.cos (a * x) / (x * Real.sqrt (x - 1))`. -/
public theorem integral_cos_div_cos_sq_eq_problem4167 (a : ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.cos (a / Real.cos θ ^ 2) =
      (1 / 2 : ℝ) * ∫ x in (1 : ℝ)..2, Real.cos (a * x) / (x * Real.sqrt (x - 1)) :=
  Problem4167.integral_cos_div_cos_sq_eq a

/-- Transformed square integral (`1 ≤ n`):
`∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) =`
`Real.pi - 2 * ∫ x in (1 : ℝ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))`. -/
public theorem integral_squareSet_eq_subst_problem4167 {n : ℕ} (hn : 1 ≤ n) :
    ∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) =
      Real.pi - 2 * ∫ x in (1 : ℝ)..2,
        Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1)) := by
  rw [integral_squareSet_eq_polar_problem4167 hn, integral_cos_div_cos_sq_eq_problem4167]
  ring

/-- Quantitative oscillatory bound (`1 ≤ n`):
`|∫ x in (1 : ℝ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| ≤ 4 / (n : ℝ)`. -/
public theorem abs_integral_cos_subst_le_problem4167 {n : ℕ} (hn : 1 ≤ n) :
    |∫ x in (1 : ℝ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| ≤ 4 / (n : ℝ) := by
  have hN : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let δ : ℝ := 1 / (n : ℝ) ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    nlinarith
  have h1d : 1 ≤ 1 + δ := by linarith
  have h1d2 : 1 + δ ≤ 2 := by linarith
  have hi1 : IntervalIntegrable
      (fun x : ℝ => Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))) volume 1 (1 + δ) :=
    Problem4167.intervalIntegrable_cos_subst ((n : ℝ) ^ 2) le_rfl h1d
  have hi2 : IntervalIntegrable
      (fun x : ℝ => Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))) volume (1 + δ) 2 :=
    Problem4167.intervalIntegrable_cos_subst ((n : ℝ) ^ 2) h1d h1d2
  have hhead : |∫ x in (1 : ℝ)..(1 + δ),
      Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| ≤ 2 / (n : ℝ) :=
    Problem4167.abs_integral_cos_subst_head hn
  have htail : |∫ x in (1 + δ)..2,
      Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| ≤ 2 / (n : ℝ) :=
    Problem4167.abs_integral_cos_subst_tail hn
  calc
    |∫ x in (1 : ℝ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))|
        = |(∫ x in (1 : ℝ)..(1 + δ), Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))) +
            ∫ x in (1 + δ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| := by
            rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    _ ≤ |∫ x in (1 : ℝ)..(1 + δ), Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| +
          |∫ x in (1 + δ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))| :=
          abs_add_le _ _
    _ ≤ 2 / (n : ℝ) + 2 / (n : ℝ) := add_le_add hhead htail
    _ = 4 / (n : ℝ) := by ring

/-- Quantitative error bound for the square integral (`1 ≤ n`):
`|(∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2)) - Real.pi| ≤ 8 / (n : ℝ)`. -/
public theorem abs_integral_squareSet_sub_pi_le_problem4167 {n : ℕ} (hn : 1 ≤ n) :
    |(∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2)) - Real.pi| ≤ 8 / (n : ℝ) := by
  rw [integral_squareSet_eq_subst_problem4167 hn]
  have halg : Real.pi - 2 * (∫ x in (1 : ℝ)..2,
      Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))) - Real.pi =
      (-2) * ∫ x in (1 : ℝ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1)) := by
    ring
  rw [halg, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  calc
    2 * |∫ x in (1 : ℝ)..2, Real.cos ((n : ℝ) ^ 2 * x) / (x * Real.sqrt (x - 1))|
        ≤ 2 * (4 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_integral_cos_subst_le_problem4167 hn) (by norm_num)
    _ = 8 / (n : ℝ) := by ring

/-- Demidovich Problem 4167 (square limit):
`Tendsto (fun n : ℕ => ∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2)) atTop (nhds Real.pi)`. -/
public theorem tendsto_squareSet_integral_problem4167 :
    Tendsto (fun n : ℕ => ∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2))
      atTop (nhds Real.pi) := by
  have h0 : Tendsto (fun n : ℕ => (8 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at h0 ⊢
  intro ε hε
  rcases h0 ε hε with ⟨N, hN⟩
  refine ⟨max 1 N, fun n hn => ?_⟩
  have h1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hN' : N ≤ n := (le_max_right 1 N).trans hn
  have hbd := abs_integral_squareSet_sub_pi_le_problem4167 h1
  have h8 : (8 : ℝ) / (n : ℝ) < ε := by
    have := hN n hN'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  rw [Real.dist_eq]
  exact hbd.trans_lt h8

/-! ### Public Theorems: Fubini + Trig-Addition Factorization Route -/

private lemma integral_symm_even_eq_two_mul {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_even : ∀ x, g (-x) = g x) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Set.Icc (-a) a, g x = 2 * ∫ x in (0 : ℝ)..a, g x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hi1 : IntervalIntegrable g volume (-a) 0 := hg_cont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume 0 a := hg_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hneg : ∫ x in (-a)..0, g x = ∫ x in (0 : ℝ)..a, g x := by
    have hc := intervalIntegral.integral_comp_neg g (a := 0) (b := a)
    simp only [neg_zero, hg_even] at hc
    exact hc.symm
  rw [hneg]
  ring

/-- Fubini + trig-addition factorization for every `n : ℕ`:
`∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) =`
`8 * (∫ x in (0 : ℝ)..(n : ℝ), Real.sin (x ^ 2)) * ∫ y in (0 : ℝ)..(n : ℝ), Real.cos (y ^ 2)`. -/
public theorem integral_squareSet_eq_eight_mul_problem4167 (n : ℕ) :
    ∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) =
      8 * (∫ x in (0 : ℝ)..(n : ℝ), Real.sin (x ^ 2)) *
        ∫ y in (0 : ℝ)..(n : ℝ), Real.cos (y ^ 2) := by
  let a : ℝ := (n : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg n
  change ∫ p in {p : ℝ × ℝ | |p.1| ≤ a ∧ |p.2| ≤ a}, Real.sin (p.1 ^ 2 + p.2 ^ 2) = _
  rw [Problem4167.squareSet_eq_prod]
  have hcongr : (fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2)) =
      fun p => Real.sin (p.1 ^ 2) * Real.cos (p.2 ^ 2) +
        Real.cos (p.1 ^ 2) * Real.sin (p.2 ^ 2) := by
    ext ⟨x, y⟩
    exact Real.sin_add (x ^ 2) (y ^ 2)
  have hi_sc : IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 ^ 2) * Real.cos (p.2 ^ 2))
      (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sin (p.1 ^ 2) * Real.cos (p.2 ^ 2))
      |>.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi_cs : IntegrableOn (fun p : ℝ × ℝ => Real.cos (p.1 ^ 2) * Real.sin (p.2 ^ 2))
      (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos (p.1 ^ 2) * Real.sin (p.2 ^ 2))
      |>.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmul1 :
      (∫ z in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, Real.sin (z.1 ^ 2) * Real.cos (z.2 ^ 2)) =
        (∫ x in Set.Icc (-a) a, Real.sin (x ^ 2)) * ∫ y in Set.Icc (-a) a, Real.cos (y ^ 2) :=
    setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun x => Real.sin (x ^ 2)) (fun y => Real.cos (y ^ 2)) (Set.Icc (-a) a) (Set.Icc (-a) a)
  have hmul2 :
      (∫ z in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, Real.cos (z.1 ^ 2) * Real.sin (z.2 ^ 2)) =
        (∫ x in Set.Icc (-a) a, Real.cos (x ^ 2)) * ∫ y in Set.Icc (-a) a, Real.sin (y ^ 2) :=
    setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun x => Real.cos (x ^ 2)) (fun y => Real.sin (y ^ 2)) (Set.Icc (-a) a) (Set.Icc (-a) a)
  rw [hcongr, integral_add hi_sc hi_cs, hmul1, hmul2]
  have hS := integral_symm_even_eq_two_mul
    (g := fun x : ℝ => Real.sin (x ^ 2)) (by fun_prop) (fun x => by rw [neg_sq]) ha
  have hC := integral_symm_even_eq_two_mul
    (g := fun y : ℝ => Real.cos (y ^ 2)) (by fun_prop) (fun y => by rw [neg_sq]) ha
  rw [hS, hC]
  ring

/-- Fresnel integral product limit deduced from Demidovich Problem 4167:
`Tendsto (fun n : ℕ => (∫ x in (0 : ℝ)..(n : ℝ), Real.sin (x ^ 2)) *`
`∫ y in (0 : ℝ)..(n : ℝ), Real.cos (y ^ 2)) atTop (nhds (Real.pi / 8))`. -/
public theorem tendsto_fresnel_product_problem4167 :
    Tendsto (fun n : ℕ => (∫ x in (0 : ℝ)..(n : ℝ), Real.sin (x ^ 2)) *
        ∫ y in (0 : ℝ)..(n : ℝ), Real.cos (y ^ 2))
      atTop (nhds (Real.pi / 8)) := by
  have heq : (fun n : ℕ => (∫ x in (0 : ℝ)..(n : ℝ), Real.sin (x ^ 2)) *
      ∫ y in (0 : ℝ)..(n : ℝ), Real.cos (y ^ 2)) =
      fun n => (∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2)) / 8 := by
    ext n
    rw [integral_squareSet_eq_eight_mul_problem4167]
    ring
  rw [heq]
  exact tendsto_squareSet_integral_problem4167.div_const 8

/-! ### Public Theorems: Compact Exhaustions and Counterexample to `Problem4166` -/

/-- `diskSet` is a monotone compact exhaustion of `Set.univ : Set (ℝ × ℝ)` satisfying both
Definition A (compact exhaustion) and Definition B (pointwise increasing) of Problem 4166. -/
public theorem diskSet_compact_exhaustion_problem4167 :
    (∀ n, IsCompact (diskSet n)) ∧ Monotone diskSet ∧ (∀ n, diskSet n ⊆ Set.univ) ∧
      (⋃ n, diskSet n = Set.univ) ∧
      (∀ D : Set (ℝ × ℝ), IsCompact D → ∀ᶠ n in atTop, D ⊆ diskSet n) := by
  have hcomp : ∀ n, IsCompact (diskSet n) := fun n => by
    have hcl : IsClosed (diskSet n) :=
      isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) continuous_const
    let R : ℝ := Real.sqrt (2 * Real.pi * n)
    refine ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))
      |>.of_isClosed_subset hcl ?_
    rintro ⟨x, y⟩ hxy
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      have : R ^ 2 = 2 * Real.pi * n := Real.sq_sqrt (by positivity)
      linarith [sq_nonneg y, show x ^ 2 + y ^ 2 ≤ 2 * Real.pi * n from hxy]
    have hy2 : y ^ 2 ≤ R ^ 2 := by
      have : R ^ 2 = 2 * Real.pi * n := Real.sq_sqrt (by positivity)
      linarith [sq_nonneg x, show x ^ 2 + y ^ 2 ≤ 2 * Real.pi * n from hxy]
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le]
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    exact ⟨by rw [← abs_of_nonneg hR]; exact sq_le_sq.mp hx2,
      by rw [← abs_of_nonneg hR]; exact sq_le_sq.mp hy2⟩
  have hmono : Monotone diskSet := fun m n hmn ⟨x, y⟩ hxy =>
    hxy.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hmn)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  have hexhaust : ∀ D : Set (ℝ × ℝ), IsCompact D → ∀ᶠ n in atTop, D ⊆ diskSet n := by
    intro D hD
    rcases hD.isBounded.subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * (max 0 R) ^ 2 / (2 * Real.pi))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ⟨x, y⟩ hxy => ?_⟩
    have hball := hR hxy
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hball
    have hx : |x| ≤ max 0 R := hball.1.trans (le_max_right 0 R)
    have hy : |y| ≤ max 0 R := hball.2.trans (le_max_right 0 R)
    have hsq_x : x ^ 2 ≤ (max 0 R) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg x]) hx
    have hsq_y : y ^ 2 ≤ (max 0 R) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg y]) hy
    have hn_ge : 2 * (max 0 R) ^ 2 / (2 * Real.pi) ≤ (n : ℝ) :=
      hN.trans (Nat.cast_le.mpr hn)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hle : 2 * (max 0 R) ^ 2 ≤ 2 * Real.pi * n := (div_le_iff₀' h2pi).mp hn_ge
    change x ^ 2 + y ^ 2 ≤ 2 * Real.pi * n
    linarith
  have hunion : ⋃ n, diskSet n = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases (Filter.eventually_atTop.mp (hexhaust {p} isCompact_singleton)) with ⟨n, hn⟩
    exact ⟨n, hn n le_rfl (Set.mem_singleton p)⟩
  exact ⟨hcomp, hmono, fun _ => Set.subset_univ _, hunion, hexhaust⟩

/-- `squareSet` is a monotone compact exhaustion of `Set.univ : Set (ℝ × ℝ)` satisfying both
Definition A (compact exhaustion) and Definition B (pointwise increasing) of Problem 4166. -/
public theorem squareSet_compact_exhaustion_problem4167 :
    (∀ n, IsCompact (squareSet n)) ∧ Monotone squareSet ∧ (∀ n, squareSet n ⊆ Set.univ) ∧
      (⋃ n, squareSet n = Set.univ) ∧
      (∀ D : Set (ℝ × ℝ), IsCompact D → ∀ᶠ n in atTop, D ⊆ squareSet n) := by
  have hcomp : ∀ n, IsCompact (squareSet n) := fun n => by
    change IsCompact {p : ℝ × ℝ | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ)}
    rw [Problem4167.squareSet_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  have hmono : Monotone squareSet := fun m n hmn ⟨x, y⟩ ⟨hx, hy⟩ =>
    ⟨hx.trans (Nat.cast_le.mpr hmn), hy.trans (Nat.cast_le.mpr hmn)⟩
  have hexhaust : ∀ D : Set (ℝ × ℝ), IsCompact D → ∀ᶠ n in atTop, D ⊆ squareSet n := by
    intro D hD
    rcases hD.isBounded.subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
    obtain ⟨N, hN⟩ := exists_nat_ge R
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ⟨x, y⟩ hxy => ?_⟩
    have hball := hR hxy
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hball
    have hnR : R ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    exact ⟨hball.1.trans hnR, hball.2.trans hnR⟩
  have hunion : ⋃ n, squareSet n = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases (Filter.eventually_atTop.mp (hexhaust {p} isCompact_singleton)) with ⟨n, hn⟩
    exact ⟨n, hn n le_rfl (Set.mem_singleton p)⟩
  exact ⟨hcomp, hmono, fun _ => Set.subset_univ _, hunion, hexhaust⟩

/-- Sign-changing counterexample showing the necessity of `f ≥ 0` in Problem 4166:
`Real.sin (p.1 ^ 2 + p.2 ^ 2)` has different exhausting-sequence limits along `diskSet` (`0`) and
`squareSet` (`π`), so it is not `IntegrableOn` `Set.univ`. -/
public theorem not_integrableOn_problem4167 :
    ¬ IntegrableOn (fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2)) Set.univ := by
  intro hint
  rw [integrableOn_univ] at hint
  let f : ℝ × ℝ → ℝ := fun p => Real.sin (p.1 ^ 2 + p.2 ^ 2)
  have hlim_exhaust : ∀ {Ω_n : ℕ → Set (ℝ × ℝ)},
      Monotone Ω_n → (∀ n, MeasurableSet (Ω_n n)) → ⋃ n, Ω_n n = Set.univ →
      Tendsto (fun n => ∫ p in Ω_n n, f p) atTop (nhds (∫ p, f p)) := by
    intro Ω_n hmono hmeas hunion
    have hF_meas : ∀ n, AEStronglyMeasurable ((Ω_n n).indicator f) volume := fun n =>
      hint.aestronglyMeasurable.indicator (hmeas n)
    have hF_bd : ∀ n, ∀ᵐ p, ‖(Ω_n n).indicator f p‖ ≤ ‖f p‖ := fun n =>
      ae_of_all _ (fun p => norm_indicator_le_norm_self f p)
    have hF_lim : ∀ᵐ p, Tendsto (fun n => (Ω_n n).indicator f p) atTop (nhds (f p)) := by
      refine ae_of_all _ (fun p => ?_)
      have hpU : p ∈ ⋃ n, Ω_n n := hunion ▸ Set.mem_univ p
      rcases Set.mem_iUnion.mp hpU with ⟨N, hN⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      exact (Set.indicator_of_mem (hmono hn hN) f).symm
    have hdct := tendsto_integral_of_dominated_convergence (fun p => ‖f p‖) hF_meas hint.norm
      hF_bd hF_lim
    have hcongr_n : ∀ n, (∫ p, (Ω_n n).indicator f p) = ∫ p in Ω_n n, f p := fun n =>
      integral_indicator (hmeas n)
    simpa only [hcongr_n] using hdct
  rcases diskSet_compact_exhaustion_problem4167 with ⟨hd_comp, hd_mono, _, hd_union, _⟩
  rcases squareSet_compact_exhaustion_problem4167 with ⟨hs_comp, hs_mono, _, hs_union, _⟩
  have hlim_disk := hlim_exhaust hd_mono (fun n => (hd_comp n).measurableSet) hd_union
  have hlim_sq := hlim_exhaust hs_mono (fun n => (hs_comp n).measurableSet) hs_union
  have hpi0 : Real.pi = ∫ p, f p :=
    tendsto_nhds_unique tendsto_squareSet_integral_problem4167 hlim_sq
  have h00 : (0 : ℝ) = ∫ p, f p :=
    tendsto_nhds_unique tendsto_diskSet_integral_problem4167 hlim_disk
  exact Real.pi_ne_zero (hpi0.trans h00.symm)

/-- Non-integrability on `ℝ × ℝ`:
`¬ Integrable (fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2))`. -/
public theorem not_integrable_problem4167 :
    ¬ Integrable (fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2)) := by
  rw [← integrableOn_univ]
  exact not_integrableOn_problem4167

/-! ### Optional `EuclideanSpace ℝ (Fin 2)` Equivalences -/

namespace Problem4167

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

private lemma norm_sq_euc2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc2_preimage_disk (n : ℕ) :
    euc2ToCart.symm ⁻¹' {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 ≤ 2 * Real.pi * n} =
      diskSet n := by
  ext ⟨x, y⟩
  rcases euc2ToCart_symm_coords x y with ⟨h0, h1⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, diskSet, norm_sq_euc2, h0, h1]

private lemma euc2_preimage_square (n : ℕ) :
    euc2ToCart.symm ⁻¹' {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ (n : ℝ) ∧ |v 1| ≤ (n : ℝ)} =
      squareSet n := by
  ext ⟨x, y⟩
  rcases euc2ToCart_symm_coords x y with ⟨h0, h1⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, squareSet, h0, h1]

private lemma sin_norm_sq_euc2ToCart_eq :
    (fun p : ℝ × ℝ => Real.sin (‖euc2ToCart.symm p‖ ^ 2)) =
      fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2) := by
  ext ⟨x, y⟩
  rcases euc2ToCart_symm_coords x y with ⟨h0, h1⟩
  rw [norm_sq_euc2, h0, h1]

end Problem4167

/-- `EuclideanSpace ℝ (Fin 2)` disk limit for Demidovich Problem 4167 (`= 0`). -/
public theorem tendsto_diskSet_integral_euclidean_problem4167 :
    Tendsto
      (fun n : ℕ =>
        ∫ v in {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 ≤ 2 * Real.pi * n}, Real.sin (‖v‖ ^ 2))
      atTop (nhds 0) := by
  have hcongr : ∀ n : ℕ,
      (∫ v in {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 ≤ 2 * Real.pi * n}, Real.sin (‖v‖ ^ 2)) =
        ∫ p in diskSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) := by
    intro n
    have hpre := (Problem4167.mp_euc2ToCart.symm.setIntegral_preimage_emb
      Problem4167.euc2ToCart.symm.measurableEmbedding
      (fun v : EuclideanSpace ℝ (Fin 2) => Real.sin (‖v‖ ^ 2))
      {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 ≤ 2 * Real.pi * n}).symm
    rw [Problem4167.euc2_preimage_disk, Problem4167.sin_norm_sq_euc2ToCart_eq] at hpre
    exact hpre
  simp_rw [hcongr]
  exact tendsto_diskSet_integral_problem4167

/-- `EuclideanSpace ℝ (Fin 2)` square limit for Demidovich Problem 4167 (`= π`). -/
public theorem tendsto_squareSet_integral_euclidean_problem4167 :
    Tendsto
      (fun n : ℕ =>
        ∫ v in {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ (n : ℝ) ∧ |v 1| ≤ (n : ℝ)},
          Real.sin (‖v‖ ^ 2))
      atTop (nhds Real.pi) := by
  have hcongr : ∀ n : ℕ,
      (∫ v in {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ (n : ℝ) ∧ |v 1| ≤ (n : ℝ)},
          Real.sin (‖v‖ ^ 2)) =
        ∫ p in squareSet n, Real.sin (p.1 ^ 2 + p.2 ^ 2) := by
    intro n
    have hpre := (Problem4167.mp_euc2ToCart.symm.setIntegral_preimage_emb
      Problem4167.euc2ToCart.symm.measurableEmbedding
      (fun v : EuclideanSpace ℝ (Fin 2) => Real.sin (‖v‖ ^ 2))
      {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ (n : ℝ) ∧ |v 1| ≤ (n : ℝ)}).symm
    rw [Problem4167.euc2_preimage_square, Problem4167.sin_norm_sq_euc2ToCart_eq] at hpre
    exact hpre
  simp_rw [hcongr]
  exact tendsto_squareSet_integral_problem4167

/-- `EuclideanSpace ℝ (Fin 2)` non-integrability for Demidovich Problem 4167. -/
public theorem not_integrable_euclidean_problem4167 :
    ¬ Integrable (fun v : EuclideanSpace ℝ (Fin 2) => Real.sin (‖v‖ ^ 2)) := by
  intro hint
  have hcomp := (Problem4167.mp_euc2ToCart.symm.integrable_comp_emb
    Problem4167.euc2ToCart.symm.measurableEmbedding
    (g := fun v : EuclideanSpace ℝ (Fin 2) => Real.sin (‖v‖ ^ 2))).mpr hint
  have hfun : (fun v : EuclideanSpace ℝ (Fin 2) => Real.sin (‖v‖ ^ 2)) ∘
      Problem4167.euc2ToCart.symm =
      fun p : ℝ × ℝ => Real.sin (p.1 ^ 2 + p.2 ^ 2) := Problem4167.sin_norm_sq_euc2ToCart_eq
  rw [hfun] at hcomp
  exact not_integrable_problem4167 hcomp

