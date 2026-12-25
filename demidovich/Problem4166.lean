/-
Problem: Demidovich Problem 4166 (PDF pp. 314–315 / book pp. 302–303 — Improper Double
Integrals, §9; Solution Manual pp. 3146–3147)
Prove that if f(x, y) is continuous and nonnegative (f(x, y) ≥ 0) on a domain S ⊆ ℝ², and S_n
(n = 1, 2, ...) is any exhausting sequence of bounded closed domains for S, then
  ∬_S f(x, y) dx dy = lim_{n → ∞} ∬_{S_n} f(x, y) dx dy,
where the left-hand side and right-hand side either both converge to the same finite value or
both diverge to +∞.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4166 — Exhausting-Sequence Independence and Convergence Criteria

Formalization of the exhausting-sequence characterization of improper double integrals for a
continuous nonnegative function `f ≥ 0` on `S ⊆ ℝ²` under both notions of exhaustion:
1. **Pointwise increasing compact exhaustion (Problem book Footnote ①, p. 302)**:
   `IsCompact (S_seq n)`, `Monotone S_seq`, `S_seq n ⊆ S`, and `⋃ n, S_seq n = S`:
   - `MeasurableSet S` follows automatically from `S = ⋃ n, S_seq n` since compact sets are closed.
   - Shrinking-leftover lemma: for any compact `T ⊆ S`, `volume (T \ S_seq n) → 0`, giving via
     `T = (T ∩ S_seq n) ∪ (T \ S_seq n)` and boundedness of continuous `f` on compact `T` that
     `∫ p in T, f p ≤ L` whenever `∫ p in S_seq n, f p → L`, and direct two-sequence independence.
   - Full Lebesgue equivalence via `lintegral_iSup'`: `∫⁻ p in S, ENNReal.ofReal (f p) =`
     `⨆ n, ∫⁻ p in S_seq n, ENNReal.ofReal (f p)`, yielding `IntegrableOn f S ↔ ∃ L, Tendsto ...`,
     limit `∫ p in S, f p` when integrable, and divergence to `atTop` when `¬ IntegrableOn f S`.
2. **Compact exhaustion (Solution manual pp. 3146–3147)**:
   `IsCompact (S_seq n)`, `S_seq n ⊆ S`, and `∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n`
   (without monotonicity on `S_seq`):
   - Manual's exact `ε`–`N`–`n₀`–`k_n` sandwich proof against an increasing reference compact
     exhaustion `T_seq`, plus the divergence comparison proof.
   - Equivalence `IntegrableOn f S ↔ ∃ I, Tendsto ...` and two-sequence independence via the
     cumulative union `T k := ⋃ i ∈ Finset.range (k + 1), S_seq i`.
3. **`EuclideanSpace ℝ (Fin 2)` equivalence** via the measure-preserving homeomorphism
   `euc2ToCart : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Problem4166

/-! ### Core Compact-Subset Helpers and Cumulative Union -/

private lemma integrableOn_of_compact_subset {S K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f S) (hK : IsCompact K) (hKS : K ⊆ S) : IntegrableOn f K :=
  (hf_cont.mono hKS).integrableOn_compact hK

private lemma integral_mono_of_compact_subset {S K1 K2 : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p) (hK2 : IsCompact K2)
    (h12 : K1 ⊆ K2) (h2S : K2 ⊆ S) :
    ∫ p in K1, f p ≤ ∫ p in K2, f p := by
  have hint2 : IntegrableOn f K2 := integrableOn_of_compact_subset hf_cont hK2 h2S
  have hnn2 : 0 ≤ᵐ[volume.restrict K2] f :=
    (ae_restrict_mem hK2.measurableSet).mono (fun p hp => hf_nn p (h2S hp))
  exact setIntegral_mono_set hint2 hnn2 (Eventually.of_forall (fun _ hp => h12 hp))

private lemma integral_nonneg_of_compact_subset {S K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ p ∈ S, 0 ≤ f p) (hK : IsCompact K) (hKS : K ⊆ S) :
    0 ≤ ∫ p in K, f p := by
  have hnn : 0 ≤ᵐ[volume.restrict K] f :=
    (ae_restrict_mem hK.measurableSet).mono (fun p hp => hf_nn p (hKS hp))
  exact integral_nonneg_of_ae hnn

private lemma ofReal_integral_eq_setLIntegral {S K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p) (hK : IsCompact K) (hKS : K ⊆ S) :
    ENNReal.ofReal (∫ p in K, f p) = ∫⁻ p in K, ENNReal.ofReal (f p) := by
  have hint : IntegrableOn f K := integrableOn_of_compact_subset hf_cont hK hKS
  have hnn : 0 ≤ᵐ[volume.restrict K] f :=
    (ae_restrict_mem hK.measurableSet).mono (fun p hp => hf_nn p (hKS hp))
  exact ofReal_integral_eq_lintegral_ofReal hint hnn

private lemma measurableSet_of_compact_iUnion {S : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_union : ⋃ n, S_seq n = S) : MeasurableSet S := by
  rw [← hS_union]
  exact MeasurableSet.iUnion (fun n => (hS_comp n).measurableSet)

private lemma iUnion_eq_of_compact_exhaustion {S : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n) :
    ⋃ n, S_seq n = S := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset hS_sub
  · intro p hp
    have hsub : ({p} : Set (ℝ × ℝ)) ⊆ S := Set.singleton_subset_iff.mpr hp
    rcases (hS_exhaust {p} hsub isCompact_singleton).exists with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn (Set.mem_singleton p)⟩

private lemma integrableOn_iff_setLIntegral_lt_top {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p) (hS_meas : MeasurableSet S) :
    IntegrableOn f S ↔ ∫⁻ p in S, ENNReal.ofReal (f p) < ⊤ := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict S) := hf_cont.aestronglyMeasurable hS_meas
  have hcongr : (fun p => ‖f p‖ₑ) =ᵐ[volume.restrict S] fun p => ENNReal.ofReal (f p) := by
    refine (ae_restrict_mem hS_meas).mono (fun p hp => ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn p hp)]
  have hlin : (∫⁻ p in S, ‖f p‖ₑ) = ∫⁻ p in S, ENNReal.ofReal (f p) :=
    lintegral_congr_ae hcongr
  constructor
  · intro hint
    rw [← hlin]
    exact hasFiniteIntegral_iff_eNorm.mp hint.hasFiniteIntegral
  · intro hlt
    refine ⟨hf_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rwa [hlin]

private def cumulativeUnion (S_seq : ℕ → Set (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ Finset.range (k + 1), S_seq i

private lemma isCompact_cumulativeUnion {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_comp : ∀ n, IsCompact (S_seq n)) (k : ℕ) :
    IsCompact (cumulativeUnion S_seq k) :=
  (Finset.range (k + 1)).isCompact_biUnion (fun i _ => hS_comp i)

private lemma monotone_cumulativeUnion (S_seq : ℕ → Set (ℝ × ℝ)) :
    Monotone (cumulativeUnion S_seq) := by
  intro k1 k2 h12
  refine Set.iUnion₂_mono' (fun i hi => ⟨i, ?_, Subset.rfl⟩)
  rw [Finset.mem_range] at hi ⊢
  omega

private lemma subset_cumulativeUnion (S_seq : ℕ → Set (ℝ × ℝ)) (k : ℕ) :
    S_seq k ⊆ cumulativeUnion S_seq k :=
  Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self k))

private lemma cumulativeUnion_subset {S : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_sub : ∀ n, S_seq n ⊆ S) (k : ℕ) :
    cumulativeUnion S_seq k ⊆ S :=
  Set.iUnion₂_subset (fun i _ => hS_sub i)

private lemma cumulativeUnion_exhaust {S : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n) :
    ∀ D ⊆ S, IsCompact D → ∀ᶠ k in atTop, D ⊆ cumulativeUnion S_seq k := by
  intro D hDS hD
  refine (hS_exhaust D hDS hD).mono (fun k hk => ?_)
  exact hk.trans (subset_cumulativeUnion S_seq k)

private lemma iUnion_cumulativeUnion {S : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_union : ⋃ n, S_seq n = S) :
    ⋃ k, cumulativeUnion S_seq k = S := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset (fun k => cumulativeUnion_subset (fun n => ?_) k)
    rw [← hS_union]
    exact Set.subset_iUnion S_seq n
  · intro p hp
    rw [← hS_union] at hp
    rcases Set.mem_iUnion.mp hp with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, subset_cumulativeUnion S_seq n hn⟩

/-! ### Step 1: Pointwise Increasing Exhaustions (`S_seq` Monotone, `⋃ n, S_seq n = S`) -/

private lemma tendsto_volume_sdiff_increasing {S T : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_union : ⋃ n, S_seq n = S)
    (hT_comp : IsCompact T) (hT_sub : T ⊆ S) :
    Tendsto (fun n => volume (T \ S_seq n)) atTop (nhds 0) := by
  let E : ℕ → Set (ℝ × ℝ) := fun n => T \ S_seq n
  have hE_meas : ∀ n, NullMeasurableSet (E n) volume := fun n =>
    (hT_comp.measurableSet.diff (hS_comp n).measurableSet).nullMeasurableSet
  have hE_anti : Antitone E := by
    intro m n hmn p hp
    exact ⟨hp.1, fun hpn => hp.2 (hS_mono hmn hpn)⟩
  have hE_fin : ∃ n, volume (E n) ≠ ⊤ := by
    refine ⟨0, ((measure_mono sdiff_subset).trans_lt hT_comp.measure_lt_top).ne⟩
  have hE_empty : ⋂ n, E n = ∅ := by
    ext p
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, E]
    intro hp
    have hpU : p ∈ ⋃ n, S_seq n := hS_union ▸ hT_sub (hp 0).1
    rcases Set.mem_iUnion.mp hpU with ⟨n, hn⟩
    exact (hp n).2 hn
  have hlim := tendsto_measure_iInter_atTop hE_meas hE_anti hE_fin
  simpa only [Function.comp_def, hE_empty, measure_empty] using hlim

private lemma integral_le_of_tendsto_increasing {S T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq : ℕ → Set (ℝ × ℝ)} {L : ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hS_lim : Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L))
    (hT_comp : IsCompact T) (hT_sub : T ⊆ S) :
    ∫ p in T, f p ≤ L := by
  rcases (hT_comp.image_of_continuousOn (hf_cont.mono hT_sub)).bddAbove with ⟨C, hC⟩
  let M : ℝ := max 0 C
  have hM_bound : ∀ p ∈ T, f p ≤ M := fun p hp => (hC ⟨p, hp, rfl⟩).trans (le_max_right 0 C)
  have hT_int : IntegrableOn f T := integrableOn_of_compact_subset hf_cont hT_comp hT_sub
  have h_le : ∀ n, ∫ p in T, f p ≤ (∫ p in S_seq n, f p) + volume.real (T \ S_seq n) * M := by
    intro n
    have hsplit : (T ∩ S_seq n) ∪ (T \ S_seq n) = T := Set.inter_union_sdiff T (S_seq n)
    have hdisj : Disjoint (T ∩ S_seq n) (T \ S_seq n) :=
      Set.disjoint_left.mpr (fun _ h1 h2 => h2.2 h1.2)
    have h_int1 : IntegrableOn f (T ∩ S_seq n) :=
      IntegrableOn.mono_set hT_int Set.inter_subset_left
    have h_int2 : IntegrableOn f (T \ S_seq n) :=
      IntegrableOn.mono_set hT_int sdiff_subset
    have hdiff_meas : MeasurableSet (T \ S_seq n) :=
      hT_comp.measurableSet.diff (hS_comp n).measurableSet
    have hM_int : IntegrableOn (fun _ : ℝ × ℝ => M) (T \ S_seq n) :=
      integrableOn_const ((measure_mono sdiff_subset).trans_lt hT_comp.measure_lt_top).ne
    have h_split_eq : ∫ p in T, f p =
        (∫ p in T ∩ S_seq n, f p) + ∫ p in T \ S_seq n, f p := by
      nth_rw 1 [← hsplit]
      exact setIntegral_union hdisj hdiff_meas h_int1 h_int2
    have h_term1 : ∫ p in T ∩ S_seq n, f p ≤ ∫ p in S_seq n, f p := by
      refine setIntegral_mono_set
        (integrableOn_of_compact_subset hf_cont (hS_comp n) (hS_sub n)) ?_
        (Eventually.of_forall (fun _ hp => hp.2))
      exact (ae_restrict_mem (hS_comp n).measurableSet).mono (fun p hp => hf_nn p (hS_sub n hp))
    have h_term2 : ∫ p in T \ S_seq n, f p ≤ volume.real (T \ S_seq n) * M := by
      have hmono := setIntegral_mono_on h_int2 hM_int hdiff_meas (fun p hp => hM_bound p hp.1)
      simpa only [setIntegral_const, smul_eq_mul] using hmono
    linarith
  have hvol_lim : Tendsto (fun n => volume (T \ S_seq n)) atTop (nhds 0) :=
    tendsto_volume_sdiff_increasing hS_comp hS_mono hS_union hT_comp hT_sub
  have hreal_lim : Tendsto (fun n => volume.real (T \ S_seq n)) atTop (nhds 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvol_lim
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using hcomp
  have hrhs_lim :
      Tendsto (fun n => (∫ p in S_seq n, f p) + volume.real (T \ S_seq n) * M) atTop (nhds L) := by
    simpa only [zero_mul, add_zero] using hS_lim.add (hreal_lim.mul_const M)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Eventually.of_forall h_le)

private lemma tendsto_integral_eq_increasing {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq T_seq : ℕ → Set (ℝ × ℝ)} {L : ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hS_lim : Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L))
    (hT_comp : ∀ m, IsCompact (T_seq m)) (hT_mono : Monotone T_seq) (hT_sub : ∀ m, T_seq m ⊆ S)
    (hT_union : ⋃ m, T_seq m = S) :
    Tendsto (fun m => ∫ p in T_seq m, f p) atTop (nhds L) := by
  have hT_ub : ∀ m, ∫ p in T_seq m, f p ≤ L := fun m =>
    integral_le_of_tendsto_increasing hf_cont hf_nn hS_comp hS_mono hS_sub hS_union hS_lim
      (hT_comp m) (hT_sub m)
  have hT_mono_int : Monotone (fun m => ∫ p in T_seq m, f p) := fun m1 m2 h12 =>
    integral_mono_of_compact_subset hf_cont hf_nn (hT_comp m2) (hT_mono h12) (hT_sub m2)
  have hT_bdd : BddAbove (Set.range fun m => ∫ p in T_seq m, f p) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hT_ub m
  let L' : ℝ := ⨆ m, ∫ p in T_seq m, f p
  have hT_lim : Tendsto (fun m => ∫ p in T_seq m, f p) atTop (nhds L') :=
    tendsto_atTop_ciSup hT_mono_int hT_bdd
  have hL'_le : L' ≤ L := le_of_tendsto hT_lim (Eventually.of_forall hT_ub)
  have hS_ub : ∀ n, ∫ p in S_seq n, f p ≤ L' := fun n =>
    integral_le_of_tendsto_increasing hf_cont hf_nn hT_comp hT_mono hT_sub hT_union hT_lim
      (hS_comp n) (hS_sub n)
  have hL_le : L ≤ L' := le_of_tendsto hS_lim (Eventually.of_forall hS_ub)
  have hLL' : L' = L := le_antisymm hL'_le hL_le
  rwa [hLL'] at hT_lim

private lemma tendsto_integral_atTop_increasing {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq T_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hS_div : Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop)
    (hT_comp : ∀ m, IsCompact (T_seq m)) (hT_mono : Monotone T_seq) (hT_sub : ∀ m, T_seq m ⊆ S)
    (hT_union : ⋃ m, T_seq m = S) :
    Tendsto (fun m => ∫ p in T_seq m, f p) atTop atTop := by
  have hT_mono_int : Monotone (fun m => ∫ p in T_seq m, f p) := fun m1 m2 h12 =>
    integral_mono_of_compact_subset hf_cont hf_nn (hT_comp m2) (hT_mono h12) (hT_sub m2)
  refine hT_mono_int.tendsto_atTop_atTop (fun B => ?_)
  by_contra hnb
  push Not at hnb
  have hT_bdd : BddAbove (Set.range fun m => ∫ p in T_seq m, f p) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (hnb m).le
  let L' : ℝ := ⨆ m, ∫ p in T_seq m, f p
  have hT_lim : Tendsto (fun m => ∫ p in T_seq m, f p) atTop (nhds L') :=
    tendsto_atTop_ciSup hT_mono_int hT_bdd
  have hS_lim : Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L') :=
    tendsto_integral_eq_increasing hf_cont hf_nn hT_comp hT_mono hT_sub hT_union hT_lim
      hS_comp hS_mono hS_sub hS_union
  rcases (Filter.tendsto_atTop.mp hS_div (L' + 1)).exists with ⟨n1, hn1⟩
  have h_le : ∫ p in S_seq n1, f p ≤ L' :=
    integral_le_of_tendsto_increasing hf_cont hf_nn hT_comp hT_mono hT_sub hT_union hT_lim
      (hS_comp n1) (hS_sub n1)
  linarith

private lemma setLIntegral_eq_iSup_increasing {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq : ℕ → Set (ℝ × ℝ)} (hf_cont : ContinuousOn f S)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    ∫⁻ p in S, ENNReal.ofReal (f p) = ⨆ n, ∫⁻ p in S_seq n, ENNReal.ofReal (f p) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (f p)
  let F : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n => (S_seq n).indicator g
  have hS_meas : MeasurableSet S := measurableSet_of_compact_iUnion hS_comp hS_union
  have hF_meas : ∀ n, AEMeasurable (F n) volume := fun n =>
    (aemeasurable_indicator_iff (hS_comp n).measurableSet).mpr
      ((hf_cont.mono (hS_sub n)).aemeasurable (hS_comp n).measurableSet).ennreal_ofReal
  have hF_mono : ∀ᵐ p, Monotone (fun n => F n p) := by
    refine ae_of_all _ (fun p n m hnm => ?_)
    dsimp only [F]
    by_cases hp : p ∈ S_seq n
    · rw [Set.indicator_of_mem hp g, Set.indicator_of_mem (hS_mono hnm hp) g]
    · rw [Set.indicator_of_notMem hp g]
      exact zero_le
  have h_sup_pt : ∀ p, ⨆ n, F n p = S.indicator g p := by
    intro p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp g]
      have hpU : p ∈ ⋃ n, S_seq n := hS_union ▸ hp
      rcases Set.mem_iUnion.mp hpU with ⟨N, hN⟩
      refine le_antisymm (iSup_le (fun n => ?_)) ?_
      · exact Set.indicator_le_self (S_seq n) g p
      · calc
          g p = F N p := (Set.indicator_of_mem hN g).symm
          _ ≤ ⨆ n, F n p := le_iSup (fun n => F n p) N
    · rw [Set.indicator_of_notMem hp g]
      have h0 : ∀ n, F n p = 0 := fun n =>
        Set.indicator_of_notMem (fun hn => hp (hS_sub n hn)) g
      simp_rw [h0]
      exact iSup_const
  have h_iSup := MeasureTheory.lintegral_iSup' hF_meas hF_mono
  have h_lhs : (∫⁻ p, ⨆ n, F n p) = ∫⁻ p in S, g p := by
    simp_rw [h_sup_pt]
    exact MeasureTheory.lintegral_indicator hS_meas g
  have h_rhs : (⨆ n, ∫⁻ p, F n p) = ⨆ n, ∫⁻ p in S_seq n, g p := by
    refine iSup_congr (fun n => ?_)
    exact MeasureTheory.lintegral_indicator (hS_comp n).measurableSet g
  rw [← h_lhs, ← h_rhs, h_iSup]

private lemma integrableOn_iff_bddAbove_increasing {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq : ℕ → Set (ℝ × ℝ)} (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    IntegrableOn f S ↔ BddAbove (Set.range fun n => ∫ p in S_seq n, f p) := by
  have hS_meas : MeasurableSet S := measurableSet_of_compact_iUnion hS_comp hS_union
  have h_iSup : ∫⁻ p in S, ENNReal.ofReal (f p) = ⨆ n, ENNReal.ofReal (∫ p in S_seq n, f p) := by
    rw [setLIntegral_eq_iSup_increasing hf_cont hS_comp hS_mono hS_sub hS_union]
    refine iSup_congr (fun n => ?_)
    exact (ofReal_integral_eq_setLIntegral hf_cont hf_nn (hS_comp n) (hS_sub n)).symm
  rw [integrableOn_iff_setLIntegral_lt_top hf_cont hf_nn hS_meas, h_iSup]
  constructor
  · intro hlt
    let K : ℝ := (⨆ n, ENNReal.ofReal (∫ p in S_seq n, f p)).toReal
    refine ⟨K, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h_le : ENNReal.ofReal (∫ p in S_seq n, f p) ≤ ⨆ k, ENNReal.ofReal (∫ p in S_seq k, f p) :=
      le_iSup (fun k => ENNReal.ofReal (∫ p in S_seq k, f p)) n
    have hK_eq : ENNReal.ofReal K = ⨆ k, ENNReal.ofReal (∫ p in S_seq k, f p) :=
      ENNReal.ofReal_toReal hlt.ne
    rw [← hK_eq] at h_le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h_le
  · rintro ⟨B, hB⟩
    have hB' : ⨆ n, ENNReal.ofReal (∫ p in S_seq n, f p) ≤ ENNReal.ofReal (max 0 B) := by
      refine iSup_le (fun n => ENNReal.ofReal_le_ofReal ?_)
      exact (hB ⟨n, rfl⟩).trans (le_max_right 0 B)
    exact hB'.trans_lt ENNReal.ofReal_lt_top

private lemma tendsto_integral_of_integrableOn_increasing {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hint : IntegrableOn f S) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds (∫ p in S, f p)) := by
  have hS_meas : MeasurableSet S := measurableSet_of_compact_iUnion hS_comp hS_union
  let g : ℝ × ℝ → ℝ := S.indicator f
  have hg_int : Integrable g := (integrable_indicator_iff hS_meas).mpr hint
  have hF_meas : ∀ n, AEStronglyMeasurable ((S_seq n).indicator g) volume := fun n =>
    hg_int.aestronglyMeasurable.indicator (hS_comp n).measurableSet
  have hF_bound : ∀ n, ∀ᵐ p, ‖(S_seq n).indicator g p‖ ≤ ‖g p‖ := fun n =>
    ae_of_all _ (fun p => norm_indicator_le_norm_self g p)
  have hF_lim : ∀ᵐ p, Tendsto (fun n => (S_seq n).indicator g p) atTop (nhds (g p)) := by
    refine ae_of_all _ (fun p => ?_)
    by_cases hp : p ∈ S
    · have hpU : p ∈ ⋃ n, S_seq n := hS_union ▸ hp
      rcases Set.mem_iUnion.mp hpU with ⟨N, hN⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      exact (Set.indicator_of_mem (hS_mono hn hN) g).symm
    · have hnot : ∀ n, p ∉ S_seq n := fun n hn => hp (hS_sub n hn)
      have hzero : ∀ n, (S_seq n).indicator g p = 0 := fun n =>
        Set.indicator_of_notMem (hnot n) g
      have hg0 : g p = 0 := Set.indicator_of_notMem hp f
      simp_rw [hzero, hg0]
      exact tendsto_const_nhds
  have hdct := tendsto_integral_of_dominated_convergence (fun p => ‖g p‖) hF_meas hg_int.norm
    hF_bound hF_lim
  have hcongr_n : ∀ n, (∫ p, (S_seq n).indicator g p) = ∫ p in S_seq n, f p := by
    intro n
    rw [integral_indicator (hS_comp n).measurableSet]
    refine setIntegral_congr_fun (hS_comp n).measurableSet (fun p hp => ?_)
    exact Set.indicator_of_mem (hS_sub n hp) f
  have hcongr_lim : (∫ p, g p) = ∫ p in S, f p := integral_indicator hS_meas
  simpa only [hcongr_n, hcongr_lim] using hdct

private lemma integrableOn_iff_exists_tendsto_increasing {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq : ℕ → Set (ℝ × ℝ)} (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    IntegrableOn f S ↔ ∃ L : ℝ, Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L) := by
  constructor
  · intro hint
    exact ⟨∫ p in S, f p,
      tendsto_integral_of_integrableOn_increasing hS_comp hS_mono hS_sub hS_union hint⟩
  · rintro ⟨L, hlim⟩
    exact (integrableOn_iff_bddAbove_increasing hf_cont hf_nn hS_comp hS_mono hS_sub hS_union).mpr
      hlim.bddAbove_range

private lemma tendsto_integral_atTop_of_not_integrableOn_increasing {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hnint : ¬ IntegrableOn f S) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop := by
  have hnb : ¬ BddAbove (Set.range fun n => ∫ p in S_seq n, f p) := fun hbdd =>
    hnint ((integrableOn_iff_bddAbove_increasing hf_cont hf_nn hS_comp hS_mono hS_sub hS_union).mpr
      hbdd)
  have hmono : Monotone (fun n => ∫ p in S_seq n, f p) := fun n1 n2 h12 =>
    integral_mono_of_compact_subset hf_cont hf_nn (hS_comp n2) (hS_mono h12) (hS_sub n2)
  refine hmono.tendsto_atTop_atTop (fun B => ?_)
  by_contra hcon
  push Not at hcon
  exact hnb ⟨B, fun _ ⟨n, hn⟩ => hn ▸ (hcon n).le⟩

/-! ### Step 2: Compact Exhaustions Without Monotonicity (Solution Manual Sandwich) -/

private lemma tendsto_sandwich_of_tendsto_ref {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq T_seq : ℕ → Set (ℝ × ℝ)} {I : ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hT_comp : ∀ k, IsCompact (T_seq k)) (hT_mono : Monotone T_seq) (hT_sub : ∀ k, T_seq k ⊆ S)
    (hT_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ k in atTop, D ⊆ T_seq k)
    (hT_lim : Tendsto (fun k => ∫ p in T_seq k, f p) atTop (nhds I)) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds I) := by
  rw [Metric.tendsto_atTop] at hT_lim ⊢
  intro ε hε
  rcases hT_lim ε hε with ⟨N, hN⟩
  rcases (Filter.eventually_atTop.mp (hS_exhaust (T_seq N) (hT_sub N) (hT_comp N))) with ⟨n0, hn0⟩
  refine ⟨n0, fun n hn => ?_⟩
  rcases (Filter.eventually_atTop.mp (hT_exhaust (S_seq n) (hS_sub n) (hS_comp n))) with ⟨k0, hk0⟩
  let k_n : ℕ := max N k0
  have hTN_Sn : T_seq N ⊆ S_seq n := hn0 n hn
  have hSn_Tkn : S_seq n ⊆ T_seq k_n := (hk0 k0 le_rfl).trans (hT_mono (le_max_right N k0))
  have h_le_lo : ∫ p in T_seq N, f p ≤ ∫ p in S_seq n, f p :=
    integral_mono_of_compact_subset hf_cont hf_nn (hS_comp n) hTN_Sn (hS_sub n)
  have h_le_hi : ∫ p in S_seq n, f p ≤ ∫ p in T_seq k_n, f p :=
    integral_mono_of_compact_subset hf_cont hf_nn (hT_comp k_n) hSn_Tkn (hT_sub k_n)
  have hTN_dist : |(∫ p in T_seq N, f p) - I| < ε := by
    simpa only [Real.dist_eq] using hN N le_rfl
  have hTkn_dist : |(∫ p in T_seq k_n, f p) - I| < ε := by
    simpa only [Real.dist_eq] using hN k_n (le_max_left N k0)
  rw [abs_lt] at hTN_dist hTkn_dist
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_atTop_sandwich_of_tendsto_atTop_ref {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S_seq T_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hT_comp : ∀ k, IsCompact (T_seq k)) (hT_sub : ∀ k, T_seq k ⊆ S)
    (hT_div : Tendsto (fun k => ∫ p in T_seq k, f p) atTop atTop) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop := by
  rw [Filter.tendsto_atTop] at hT_div ⊢
  intro M
  rcases Filter.eventually_atTop.mp (hT_div M) with ⟨N1, hN1⟩
  rcases (Filter.eventually_atTop.mp (hS_exhaust (T_seq N1) (hT_sub N1) (hT_comp N1))) with
    ⟨n1, hn1⟩
  rw [Filter.eventually_atTop]
  refine ⟨n1, fun n hn => ?_⟩
  have h_le : ∫ p in T_seq N1, f p ≤ ∫ p in S_seq n, f p :=
    integral_mono_of_compact_subset hf_cont hf_nn (hS_comp n) (hn1 n hn) (hS_sub n)
  exact (hN1 N1 le_rfl).trans h_le

end Problem4166

/-! ### Public Theorems — Definition B: Pointwise Increasing Exhaustions (Footnote ①, p. 302) -/

/-- Shrinking-leftover lemma for a pointwise increasing compact exhaustion `S_seq` of `S`:
for any compact subset `T ⊆ S`, `volume (T \ S_seq n) → 0` as `n → ∞`. -/
public theorem tendsto_volume_sdiff_increasing_exhaustion_problem4166
    {S T : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_union : ⋃ n, S_seq n = S)
    (hT_comp : IsCompact T) (hT_sub : T ⊆ S) :
    Tendsto (fun n => volume (T \ S_seq n)) atTop (nhds 0) :=
  Problem4166.tendsto_volume_sdiff_increasing hS_comp hS_mono hS_union hT_comp hT_sub

/-- Compact-majorant bound: for continuous `f ≥ 0` on `S`, if a pointwise increasing compact
exhaustion `S_seq` of `S` has `∫ p in S_seq n, f p → L`, then `∫ p in T, f p ≤ L` for every
compact subset `T ⊆ S`. -/
public theorem integral_le_of_tendsto_increasing_exhaustion_problem4166
    {S T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)} {L : ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hS_lim : Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L))
    (hT_comp : IsCompact T) (hT_sub : T ⊆ S) :
    ∫ p in T, f p ≤ L :=
  Problem4166.integral_le_of_tendsto_increasing hf_cont hf_nn hS_comp hS_mono hS_sub hS_union hS_lim
    hT_comp hT_sub

/-- Two-sequence finite-limit independence under Definition B: any two pointwise increasing
compact exhaustions `S_seq` and `T_seq` of `S` converge to the same limit `L`. -/
public theorem tendsto_integral_eq_of_increasing_exhaustions_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq T_seq : ℕ → Set (ℝ × ℝ)} {L : ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hS_lim : Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L))
    (hT_comp : ∀ m, IsCompact (T_seq m)) (hT_mono : Monotone T_seq) (hT_sub : ∀ m, T_seq m ⊆ S)
    (hT_union : ⋃ m, T_seq m = S) :
    Tendsto (fun m => ∫ p in T_seq m, f p) atTop (nhds L) :=
  Problem4166.tendsto_integral_eq_increasing hf_cont hf_nn hS_comp hS_mono hS_sub hS_union hS_lim
    hT_comp hT_mono hT_sub hT_union

/-- Two-sequence divergence independence under Definition B: if a pointwise increasing compact
exhaustion `S_seq` diverges to `+∞`, so does any other pointwise increasing compact exhaustion
`T_seq` of `S`. -/
public theorem tendsto_integral_atTop_of_increasing_exhaustions_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq T_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hS_div : Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop)
    (hT_comp : ∀ m, IsCompact (T_seq m)) (hT_mono : Monotone T_seq) (hT_sub : ∀ m, T_seq m ⊆ S)
    (hT_union : ⋃ m, T_seq m = S) :
    Tendsto (fun m => ∫ p in T_seq m, f p) atTop atTop :=
  Problem4166.tendsto_integral_atTop_increasing hf_cont hf_nn hS_comp hS_mono hS_sub hS_union hS_div
    hT_comp hT_mono hT_sub hT_union

/-- `ℝ≥0∞` Monotone Convergence identity for a pointwise increasing compact exhaustion `S_seq`:
`∫⁻ p in S, ENNReal.ofReal (f p) = ⨆ n, ∫⁻ p in S_seq n, ENNReal.ofReal (f p)`. -/
public theorem setLIntegral_eq_iSup_of_increasing_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    ∫⁻ p in S, ENNReal.ofReal (f p) = ⨆ n, ∫⁻ p in S_seq n, ENNReal.ofReal (f p) :=
  Problem4166.setLIntegral_eq_iSup_increasing hf_cont hS_comp hS_mono hS_sub hS_union

/-- `ℝ≥0∞` Monotone Convergence limit for a pointwise increasing compact exhaustion `S_seq`:
`Tendsto (fun n => ∫⁻ p in S_seq n, ENNReal.ofReal (f p)) atTop`
`(nhds (∫⁻ p in S, ENNReal.ofReal (f p)))`. -/
public theorem tendsto_setLIntegral_of_increasing_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    Tendsto (fun n => ∫⁻ p in S_seq n, ENNReal.ofReal (f p)) atTop
      (nhds (∫⁻ p in S, ENNReal.ofReal (f p))) := by
  rw [setLIntegral_eq_iSup_of_increasing_exhaustion_problem4166 hf_cont hS_comp hS_mono hS_sub
    hS_union]
  refine tendsto_atTop_iSup (fun n1 n2 h12 => ?_)
  exact lintegral_mono' (Measure.restrict_mono (hS_mono h12) le_rfl) le_rfl

/-- Boundedness equivalence for a pointwise increasing compact exhaustion `S_seq` of `S`:
`IntegrableOn f S ↔ BddAbove (Set.range fun n => ∫ p in S_seq n, f p)`. -/
public theorem integrableOn_iff_bddAbove_of_increasing_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    IntegrableOn f S ↔ BddAbove (Set.range fun n => ∫ p in S_seq n, f p) :=
  Problem4166.integrableOn_iff_bddAbove_increasing hf_cont hf_nn hS_comp hS_mono hS_sub hS_union

/-- Demidovich Problem 4166 (Definition B, convergence equivalence): for continuous `f ≥ 0` on
`S` and any pointwise increasing compact exhaustion `S_seq` of `S`,
`IntegrableOn f S ↔ ∃ L : ℝ, Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L)`. -/
public theorem integrableOn_iff_exists_tendsto_of_increasing_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    IntegrableOn f S ↔ ∃ L : ℝ, Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds L) :=
  Problem4166.integrableOn_iff_exists_tendsto_increasing hf_cont hf_nn hS_comp hS_mono hS_sub
    hS_union

/-- Demidovich Problem 4166 (Definition B, value of convergent limit): when `IntegrableOn f S`,
`∫ p in S_seq n, f p → ∫ p in S, f p`. -/
public theorem tendsto_integral_of_integrableOn_of_increasing_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hint : IntegrableOn f S) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds (∫ p in S, f p)) :=
  Problem4166.tendsto_integral_of_integrableOn_increasing hS_comp hS_mono hS_sub hS_union
    hint

/-- Demidovich Problem 4166 (Definition B, divergence): when `¬ IntegrableOn f S`,
`∫ p in S_seq n, f p → +∞`. -/
public theorem tendsto_integral_atTop_of_not_integrableOn_of_increasing_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) (hnint : ¬ IntegrableOn f S) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop :=
  Problem4166.tendsto_integral_atTop_of_not_integrableOn_increasing hf_cont hf_nn hS_comp hS_mono
    hS_sub hS_union hnint

/-! ### Public Theorems — Definition A: Compact Exhaustions (Solution Manual pp. 3146–3147) -/

/-- Any compact exhaustion `S_seq` of `S` automatically covers `S` (`⋃ n, S_seq n = S`) because
singletons are compact. -/
public theorem iUnion_eq_of_compact_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {S_seq : ℕ → Set (ℝ × ℝ)} (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n) :
    ⋃ n, S_seq n = S :=
  Problem4166.iUnion_eq_of_compact_exhaustion hS_sub hS_exhaust

/-- Demidovich solution manual sandwich proof (convergent case): for any compact exhaustion `S_seq`
(not necessarily monotone) and any monotone compact exhaustion `T_seq`, if `∫ in T_seq k, f → I`,
then `∫ in S_seq n, f → I`. -/
public theorem tendsto_compact_exhaustion_of_tendsto_ref_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq T_seq : ℕ → Set (ℝ × ℝ)} {I : ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hT_comp : ∀ k, IsCompact (T_seq k)) (hT_mono : Monotone T_seq) (hT_sub : ∀ k, T_seq k ⊆ S)
    (hT_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ k in atTop, D ⊆ T_seq k)
    (hT_lim : Tendsto (fun k => ∫ p in T_seq k, f p) atTop (nhds I)) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds I) :=
  Problem4166.tendsto_sandwich_of_tendsto_ref hf_cont hf_nn hS_comp hS_sub hS_exhaust
    hT_comp hT_mono hT_sub hT_exhaust hT_lim

/-- Demidovich solution manual sandwich proof (divergent case): for any compact exhaustion `S_seq`
(not necessarily monotone) and compact sequence `T_seq ⊆ S`, if `∫ in T_seq k, f → +∞`,
then `∫ in S_seq n, f → +∞`. -/
public theorem tendsto_atTop_compact_exhaustion_of_tendsto_atTop_ref_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq T_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hT_comp : ∀ k, IsCompact (T_seq k)) (hT_sub : ∀ k, T_seq k ⊆ S)
    (hT_div : Tendsto (fun k => ∫ p in T_seq k, f p) atTop atTop) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop :=
  Problem4166.tendsto_atTop_sandwich_of_tendsto_atTop_ref hf_cont hf_nn hS_comp hS_sub hS_exhaust
    hT_comp hT_sub hT_div

/-- Demidovich Problem 4166 (Definition A, value of convergent limit): for any compact exhaustion
`S_seq` of `S` (not necessarily monotone), if `IntegrableOn f S`, then
`∫ p in S_seq n, f p → ∫ p in S, f p`. -/
public theorem tendsto_integral_of_integrableOn_compact_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hint : IntegrableOn f S) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds (∫ p in S, f p)) := by
  let T := Problem4166.cumulativeUnion S_seq
  have hS_union : ⋃ n, S_seq n = S := Problem4166.iUnion_eq_of_compact_exhaustion hS_sub hS_exhaust
  have hT_comp := Problem4166.isCompact_cumulativeUnion hS_comp
  have hT_mono := Problem4166.monotone_cumulativeUnion S_seq
  have hT_sub := Problem4166.cumulativeUnion_subset hS_sub
  have hT_exhaust := Problem4166.cumulativeUnion_exhaust hS_exhaust
  have hT_union := Problem4166.iUnion_cumulativeUnion hS_union
  have hT_lim := Problem4166.tendsto_integral_of_integrableOn_increasing hT_comp hT_mono
    hT_sub hT_union hint
  exact Problem4166.tendsto_sandwich_of_tendsto_ref hf_cont hf_nn hS_comp hS_sub hS_exhaust
    hT_comp hT_mono hT_sub hT_exhaust hT_lim

/-- Demidovich Problem 4166 (Definition A, divergence): for any compact exhaustion `S_seq` of `S`
(not necessarily monotone), if `¬ IntegrableOn f S`, then `∫ p in S_seq n, f p → +∞`. -/
public theorem tendsto_integral_atTop_of_not_integrableOn_compact_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hnint : ¬ IntegrableOn f S) :
    Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop := by
  let T := Problem4166.cumulativeUnion S_seq
  have hS_union : ⋃ n, S_seq n = S := Problem4166.iUnion_eq_of_compact_exhaustion hS_sub hS_exhaust
  have hT_comp := Problem4166.isCompact_cumulativeUnion hS_comp
  have hT_mono := Problem4166.monotone_cumulativeUnion S_seq
  have hT_sub := Problem4166.cumulativeUnion_subset hS_sub
  have hT_union := Problem4166.iUnion_cumulativeUnion hS_union
  have hT_div := Problem4166.tendsto_integral_atTop_of_not_integrableOn_increasing hf_cont hf_nn
    hT_comp hT_mono hT_sub hT_union hnint
  exact Problem4166.tendsto_atTop_sandwich_of_tendsto_atTop_ref hf_cont hf_nn hS_comp hS_sub
    hS_exhaust hT_comp hT_sub hT_div

/-- Demidovich Problem 4166 (Definition A, convergence equivalence): for continuous `f ≥ 0` on
`S` and any compact exhaustion `S_seq` of `S` (not necessarily monotone),
`IntegrableOn f S ↔ ∃ I : ℝ, Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds I)`. -/
public theorem integrableOn_iff_exists_tendsto_compact_exhaustion_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n) :
    IntegrableOn f S ↔ ∃ I : ℝ, Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds I) := by
  constructor
  · intro hint
    exact ⟨∫ p in S, f p,
      tendsto_integral_of_integrableOn_compact_exhaustion_problem4166 hf_cont hf_nn hS_comp hS_sub
        hS_exhaust hint⟩
  · rintro ⟨I, hlim⟩
    by_contra hnint
    have hdiv := tendsto_integral_atTop_of_not_integrableOn_compact_exhaustion_problem4166
      hf_cont hf_nn hS_comp hS_sub hS_exhaust hnint
    rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv (I + 1)) with ⟨n1, hn1⟩
    rcases Metric.tendsto_atTop.mp hlim 1 zero_lt_one with ⟨n2, hn2⟩
    let n := max n1 n2
    have hge := hn1 n (le_max_left n1 n2)
    have hlt := hn2 n (le_max_right n1 n2)
    rw [Real.dist_eq, abs_lt] at hlt
    linarith

/-- Two-sequence finite-limit independence under Definition A (arbitrary non-monotone compact
exhaustions): if `S_seq` converges to `I`, so does any compact exhaustion `T_seq` of `S`. -/
public theorem tendsto_integral_eq_of_compact_exhaustions_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq T_seq : ℕ → Set (ℝ × ℝ)} {I : ℝ}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hS_lim : Tendsto (fun n => ∫ p in S_seq n, f p) atTop (nhds I))
    (hT_comp : ∀ m, IsCompact (T_seq m)) (hT_sub : ∀ m, T_seq m ⊆ S)
    (hT_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ m in atTop, D ⊆ T_seq m) :
    Tendsto (fun m => ∫ p in T_seq m, f p) atTop (nhds I) := by
  have hint : IntegrableOn f S :=
    (integrableOn_iff_exists_tendsto_compact_exhaustion_problem4166 hf_cont hf_nn hS_comp hS_sub
      hS_exhaust).mpr ⟨I, hS_lim⟩
  have hS_lim' := tendsto_integral_of_integrableOn_compact_exhaustion_problem4166
    hf_cont hf_nn hS_comp hS_sub hS_exhaust hint
  have hI_eq : I = ∫ p in S, f p := tendsto_nhds_unique hS_lim hS_lim'
  rw [hI_eq]
  exact tendsto_integral_of_integrableOn_compact_exhaustion_problem4166
    hf_cont hf_nn hT_comp hT_sub hT_exhaust hint

/-- Two-sequence divergence independence under Definition A (arbitrary non-monotone compact
exhaustions): if `S_seq` diverges to `+∞`, so does any compact exhaustion `T_seq` of `S`. -/
public theorem tendsto_integral_atTop_of_compact_exhaustions_problem4166
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {S_seq T_seq : ℕ → Set (ℝ × ℝ)}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ p ∈ S, 0 ≤ f p)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n)
    (hS_div : Tendsto (fun n => ∫ p in S_seq n, f p) atTop atTop)
    (hT_comp : ∀ m, IsCompact (T_seq m)) (hT_sub : ∀ m, T_seq m ⊆ S)
    (hT_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ m in atTop, D ⊆ T_seq m) :
    Tendsto (fun m => ∫ p in T_seq m, f p) atTop atTop := by
  have hnint : ¬ IntegrableOn f S := by
    intro hint
    have hlim := tendsto_integral_of_integrableOn_compact_exhaustion_problem4166
      hf_cont hf_nn hS_comp hS_sub hS_exhaust hint
    rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS_div ((∫ p in S, f p) + 1)) with
      ⟨n1, hn1⟩
    rcases Metric.tendsto_atTop.mp hlim 1 zero_lt_one with ⟨n2, hn2⟩
    let n := max n1 n2
    have hge := hn1 n (le_max_left n1 n2)
    have hlt := hn2 n (le_max_right n1 n2)
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  exact tendsto_integral_atTop_of_not_integrableOn_compact_exhaustion_problem4166
    hf_cont hf_nn hT_comp hT_sub hT_exhaust hnint

/-! ### Optional `EuclideanSpace ℝ (Fin 2)` Equivalences -/

namespace Problem4166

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

private lemma euc2ToCart_coords (v : EuclideanSpace ℝ (Fin 2)) :
    euc2ToCart v = (v 0, v 1) := by
  have h : euc2ToCart.symm (v 0, v 1) = v := by
    ext i
    rcases euc2ToCart_symm_coords (v 0) (v 1) with ⟨h0, h1⟩
    fin_cases i
    · exact h0
    · exact h1
  calc
    euc2ToCart v = euc2ToCart (euc2ToCart.symm (v 0, v 1)) := by rw [h]
    _ = (v 0, v 1) := euc2ToCart.apply_symm_apply (v 0, v 1)

private lemma continuous_euc2ToCart_symm : Continuous euc2ToCart.symm := by
  have hlin : Continuous (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ → Fin 2 → ℝ) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 _).comp hlin

private lemma continuous_euc2ToCart : Continuous euc2ToCart := by
  have h0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) => v 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) => v 1) := PiLp.continuous_apply 2 _ 1
  have hpair : Continuous (fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) := h0.prodMk h1
  simpa only [funext euc2ToCart_coords] using hpair

private lemma preimage_symm_eq_image (K : Set (EuclideanSpace ℝ (Fin 2))) :
    euc2ToCart.symm ⁻¹' K = euc2ToCart '' K := by
  ext q
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hq
    exact ⟨euc2ToCart.symm q, hq, euc2ToCart.apply_symm_apply q⟩
  · rintro ⟨v, hv, rfl⟩
    simpa only [MeasurableEquiv.symm_apply_apply] using hv

private lemma preimage_eq_image_symm (D : Set (ℝ × ℝ)) :
    euc2ToCart ⁻¹' D = euc2ToCart.symm '' D := by
  ext v
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hv
    exact ⟨euc2ToCart v, hv, euc2ToCart.symm_apply_apply v⟩
  · rintro ⟨q, hq, rfl⟩
    simpa only [MeasurableEquiv.apply_symm_apply] using hq

private lemma isCompact_preimage_symm_iff {K : Set (EuclideanSpace ℝ (Fin 2))} :
    IsCompact (euc2ToCart.symm ⁻¹' K) ↔ IsCompact K := by
  constructor
  · intro hK
    have hK' : IsCompact (euc2ToCart.symm '' (euc2ToCart.symm ⁻¹' K)) :=
      hK.image continuous_euc2ToCart_symm
    have heq : euc2ToCart.symm '' (euc2ToCart.symm ⁻¹' K) = K := by
      rw [preimage_symm_eq_image]
      ext v
      simp only [Set.mem_image]
      constructor
      · rintro ⟨q, ⟨u, hu, rfl⟩, rfl⟩
        simpa only [MeasurableEquiv.symm_apply_apply] using hu
      · intro hv
        exact ⟨euc2ToCart v, ⟨v, hv, rfl⟩, euc2ToCart.symm_apply_apply v⟩
    rwa [heq] at hK'
  · intro hK
    rw [preimage_symm_eq_image]
    exact hK.image continuous_euc2ToCart

private lemma setIntegral_preimage_euc2ToCart_symm (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    ∫ q in euc2ToCart.symm ⁻¹' K, f (euc2ToCart.symm q) = ∫ v in K, f v :=
  mp_euc2ToCart.symm.setIntegral_preimage_emb euc2ToCart.symm.measurableEmbedding f K

private lemma integrableOn_euc2ToCart_symm_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IntegrableOn f S ↔ IntegrableOn (fun q => f (euc2ToCart.symm q)) (euc2ToCart.symm ⁻¹' S) :=
  (mp_euc2ToCart.symm.integrableOn_comp_preimage euc2ToCart.symm.measurableEmbedding
    (f := f) (s := S)).symm

end Problem4166

/-- `EuclideanSpace ℝ (Fin 2)` equivalence for Demidovich Problem 4166 (Definition B, pointwise
increasing compact exhaustion):
`IntegrableOn f S ↔ ∃ L : ℝ, Tendsto (fun n => ∫ v in S_seq n, f v) atTop (nhds L)`. -/
public theorem integrableOn_iff_exists_tendsto_increasing_euclidean_problem4166
    {S : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {S_seq : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ v ∈ S, 0 ≤ f v)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_mono : Monotone S_seq) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_union : ⋃ n, S_seq n = S) :
    IntegrableOn f S ↔ ∃ L : ℝ, Tendsto (fun n => ∫ v in S_seq n, f v) atTop (nhds L) := by
  let S' : Set (ℝ × ℝ) := Problem4166.euc2ToCart.symm ⁻¹' S
  let f' : ℝ × ℝ → ℝ := f ∘ Problem4166.euc2ToCart.symm
  let S'_seq : ℕ → Set (ℝ × ℝ) := fun n => Problem4166.euc2ToCart.symm ⁻¹' S_seq n
  have hf'_cont : ContinuousOn f' S' :=
    hf_cont.comp Problem4166.continuous_euc2ToCart_symm.continuousOn (fun _ hq => hq)
  have hf'_nn : ∀ q ∈ S', 0 ≤ f' q := fun _ hq => hf_nn _ hq
  have hS'_comp : ∀ n, IsCompact (S'_seq n) := fun n =>
    Problem4166.isCompact_preimage_symm_iff.mpr (hS_comp n)
  have hS'_mono : Monotone S'_seq := fun n1 n2 h12 _ hq => hS_mono h12 hq
  have hS'_sub : ∀ n, S'_seq n ⊆ S' := fun n _ hq => hS_sub n hq
  have hS'_union : ⋃ n, S'_seq n = S' := by
    rw [← Set.preimage_iUnion, hS_union]
  have h_eqv := integrableOn_iff_exists_tendsto_of_increasing_exhaustion_problem4166
    hf'_cont hf'_nn hS'_comp hS'_mono hS'_sub hS'_union
  have h_int_eq : (fun n => ∫ q in S'_seq n, f' q) = fun n => ∫ v in S_seq n, f v := by
    ext n
    exact Problem4166.setIntegral_preimage_euc2ToCart_symm f (S_seq n)
  dsimp only [S', f', S'_seq, Function.comp_def] at h_eqv h_int_eq
  rw [Problem4166.integrableOn_euc2ToCart_symm_iff f S, h_eqv, h_int_eq]

/-- `EuclideanSpace ℝ (Fin 2)` equivalence for Demidovich Problem 4166 (Definition A, compact
exhaustion without monotonicity):
`IntegrableOn f S ↔ ∃ I : ℝ, Tendsto (fun n => ∫ v in S_seq n, f v) atTop (nhds I)`. -/
public theorem integrableOn_iff_exists_tendsto_compact_euclidean_problem4166
    {S : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {S_seq : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hf_cont : ContinuousOn f S) (hf_nn : ∀ v ∈ S, 0 ≤ f v)
    (hS_comp : ∀ n, IsCompact (S_seq n)) (hS_sub : ∀ n, S_seq n ⊆ S)
    (hS_exhaust : ∀ D ⊆ S, IsCompact D → ∀ᶠ n in atTop, D ⊆ S_seq n) :
    IntegrableOn f S ↔ ∃ I : ℝ, Tendsto (fun n => ∫ v in S_seq n, f v) atTop (nhds I) := by
  let S' : Set (ℝ × ℝ) := Problem4166.euc2ToCart.symm ⁻¹' S
  let f' : ℝ × ℝ → ℝ := f ∘ Problem4166.euc2ToCart.symm
  let S'_seq : ℕ → Set (ℝ × ℝ) := fun n => Problem4166.euc2ToCart.symm ⁻¹' S_seq n
  have hf'_cont : ContinuousOn f' S' :=
    hf_cont.comp Problem4166.continuous_euc2ToCart_symm.continuousOn (fun _ hq => hq)
  have hf'_nn : ∀ q ∈ S', 0 ≤ f' q := fun _ hq => hf_nn _ hq
  have hS'_comp : ∀ n, IsCompact (S'_seq n) := fun n =>
    Problem4166.isCompact_preimage_symm_iff.mpr (hS_comp n)
  have hS'_sub : ∀ n, S'_seq n ⊆ S' := fun n _ hq => hS_sub n hq
  have hS'_exhaust : ∀ D ⊆ S', IsCompact D → ∀ᶠ n in atTop, D ⊆ S'_seq n := by
    intro D hDS hD
    let D' : Set (EuclideanSpace ℝ (Fin 2)) := Problem4166.euc2ToCart ⁻¹' D
    have hD'_sub : D' ⊆ S := by
      rintro v hv
      have hq : Problem4166.euc2ToCart.symm (Problem4166.euc2ToCart v) ∈ S := hDS hv
      simpa only [MeasurableEquiv.symm_apply_apply] using hq
    have hD'_comp : IsCompact D' := by
      dsimp only [D']
      rw [Problem4166.preimage_eq_image_symm]
      exact hD.image Problem4166.continuous_euc2ToCart_symm
    refine (hS_exhaust D' hD'_sub hD'_comp).mono (fun n hn q hq => hn ?_)
    change Problem4166.euc2ToCart (Problem4166.euc2ToCart.symm q) ∈ D
    simpa only [MeasurableEquiv.apply_symm_apply] using hq
  have h_eqv := integrableOn_iff_exists_tendsto_compact_exhaustion_problem4166
    hf'_cont hf'_nn hS'_comp hS'_sub hS'_exhaust
  have h_int_eq : (fun n => ∫ q in S'_seq n, f' q) = fun n => ∫ v in S_seq n, f v := by
    ext n
    exact Problem4166.setIntegral_preimage_euc2ToCart_symm f (S_seq n)
  dsimp only [S', f', S'_seq, Function.comp_def] at h_eqv h_int_eq
  rw [Problem4166.integrableOn_euc2ToCart_symm_iff f S, h_eqv, h_int_eq]
