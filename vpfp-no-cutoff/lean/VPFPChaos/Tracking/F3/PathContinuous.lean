module

public import VPFPChaos.Tracking.F3.KaBound
public import VPFPChaos.Tracking.S3.Holder
public import VPFPChaos.Tracking.F2.Bias

/-!
# Block F3: time continuity of the stopped objects

Continuity in time on `[0,T]` of the mollified kernel `K_a`, of the reference field along a
continuous path (from the S3 Holder modulus and the spatial Lipschitz bound), and hence of
`c_i(s)` along a solution of `trkF1_IsSolN`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A4
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The double-mollified kernel `K_a` is continuous in space. -/
lemma trkF3_Ka_continuous (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Continuous (trkF1_Ka φ a) := by
  obtain ⟨CK, hCK0, hCK⟩ := trkF3_Ka_lipschitz φ hφ
  let L : ℝ := CK * a ^ (-(3 : ℝ))
  have hLnn : 0 ≤ L := mul_nonneg hCK0 (Real.rpow_nonneg ha.le _)
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
  have h := hCK a ha x y
  have hxy : ‖trkF1_Ka φ a y - trkF1_Ka φ a x‖ ≤ L * ‖y - x‖ := by
    dsimp [L]
    simpa [norm_sub_rev] using h
  have hylt : ‖y - x‖ < ε / (L + 1) := by
    simpa [dist_eq_norm] using hy
  rw [dist_eq_norm]
  have hbound : ‖trkF1_Ka φ a y - trkF1_Ka φ a x‖ < ε := by
    by_cases hL0 : L = 0
    · have hle0 : ‖trkF1_Ka φ a y - trkF1_Ka φ a x‖ ≤ 0 := by
        simpa [hL0] using hxy
      exact lt_of_le_of_lt hle0 hε
    · have hLpos : 0 < L := lt_of_le_of_ne hLnn (Ne.symm hL0)
      have hmul : L * ‖y - x‖ < L * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_left hylt hLpos
      have hratio : L * (ε / (L + 1)) < ε := by
        have hLlt : L < L + 1 := by linarith
        have hdiv : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr hLlt
        have heq : L * (ε / (L + 1)) = ε * (L / (L + 1)) := by
          field_simp [show L + 1 ≠ 0 by linarith]
        rw [heq]
        nlinarith [hε, hdiv, hLnn]
      exact lt_of_le_of_lt hxy (lt_trans hmul hratio)
  exact hbound

/-- Joint continuity along a continuous position path from the S3 time modulus and the
spatial Lipschitz bound. -/
lemma trkF3_E_comp_continuousOn
    {E : ℝ → Pos → Pos} {X : ℝ → Pos} {T C0 CS : ℝ}
    (hX : ContinuousOn X (Icc (0 : ℝ) T))
    (hCS0 : 0 ≤ CS) (hC0 : 0 ≤ C0)
    (htime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    (hspace : ∀ s ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E s x - E s y‖ ≤ C0 * ‖x - y‖) :
    ContinuousOn (fun s : ℝ => E s (X s)) (Icc (0 : ℝ) T) := by
  rw [Metric.continuousOn_iff]
  intro s0 hs0 ε hε
  -- choose a spatial modulus
  let η : ℝ := ε / (2 * (C0 + 1))
  have hη : 0 < η := by positivity
  have hXat : ∀ ε' > 0, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) T, |s - s0| < δ →
      ‖X s - X s0‖ < ε' := by
    intro ε' hε'
    have hcont := Metric.continuousWithinAt_iff.mp
      (show ContinuousWithinAt X (Icc (0 : ℝ) T) s0 from hX s0 hs0) ε' hε'
    obtain ⟨δ, hδ, hδb⟩ := hcont
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    have hdist' : dist s s0 < δ := by simpa [Real.dist_eq] using hdist
    simpa [dist_eq_norm] using hδb hs hdist'
  obtain ⟨δX, hδXpos, hδX⟩ := hXat η hη
  -- choose a time modulus
  let εt : ℝ := ε / (2 * (CS + 1))
  have hεt : 0 < εt := by positivity
  let δt : ℝ := εt ^ (4 : ℕ)
  have hδtpos : 0 < δt := by positivity
  have htime_small : ∀ s ∈ Icc (0 : ℝ) T, |s - s0| < δt →
      CS * |s - s0| ^ (1 / 4 : ℝ) < ε / 2 := by
    intro s hs hsδ
    have hpow_lt : |s - s0| ^ (1 / 4 : ℝ) < εt := by
      have hbase : 0 ≤ |s - s0| := abs_nonneg _
      calc |s - s0| ^ (1 / 4 : ℝ)
          < δt ^ (1 / 4 : ℝ) := by
            exact Real.rpow_lt_rpow hbase hsδ (by norm_num)
        _ = (εt ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := rfl
        _ = εt := by
            rw [← Real.rpow_natCast εt 4, ← Real.rpow_mul hεt.le]
            norm_num
    calc CS * |s - s0| ^ (1 / 4 : ℝ)
        ≤ (CS + 1) * |s - s0| ^ (1 / 4 : ℝ) := by
          have hpow_nn : 0 ≤ |s - s0| ^ (1 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
          nlinarith
      _ < (CS + 1) * εt := mul_lt_mul_of_pos_left hpow_lt (by linarith)
      _ = ε / 2 := by
          dsimp [εt]
          field_simp [show CS + 1 ≠ 0 by linarith]
  refine ⟨min δX δt, lt_min hδXpos hδtpos, fun s hs hdist => ?_⟩
  have hsd_x : |s - s0| < δX := by
    have h1 : dist s s0 < min δX δt := by simpa [Real.dist_eq] using hdist
    have h2 : |s - s0| < δX := lt_of_lt_of_le h1 (min_le_left _ _)
    exact h2
  have hsd_t : |s - s0| < δt := lt_of_lt_of_le
    (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
  have hXsmall := hδX s hs hsd_x
  have hTsmall := htime_small s hs hsd_t
  have hsplit : E s (X s) - E s0 (X s0) =
      (E s (X s) - E s0 (X s)) + (E s0 (X s) - E s0 (X s0)) := by abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖E s (X s) - E s0 (X s)‖ ≤ CS * |s - s0| ^ (1 / 4 : ℝ) :=
    htime s hs s0 hs0 (X s)
  have h2 : ‖E s0 (X s) - E s0 (X s0)‖ ≤ C0 * ‖X s - X s0‖ :=
    hspace s0 hs0 (X s) (X s0)
  have h3 : C0 * ‖X s - X s0‖ < ε / 2 := by
    have : C0 * ‖X s - X s0‖ ≤ (C0 + 1) * ‖X s - X s0‖ := by
      nlinarith [norm_nonneg (X s - X s0)]
    calc C0 * ‖X s - X s0‖
        ≤ (C0 + 1) * ‖X s - X s0‖ := this
      _ < (C0 + 1) * η := mul_lt_mul_of_pos_left hXsmall (by linarith)
      _ = ε / 2 := by
          dsimp [η]
          field_simp [show C0 + 1 ≠ 0 by linarith]
  have hsum : ‖(E s (X s) - E s0 (X s)) + (E s0 (X s) - E s0 (X s0))‖ ≤
      ‖E s (X s) - E s0 (X s)‖ + ‖E s0 (X s) - E s0 (X s0)‖ := norm_add_le _ _
  linarith


/-- A finite sum of continuous-on functions into an additive topological monoid is
continuous. -/
lemma trkF3_continuousOn_finset_sum {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuousOn_const (c := (0 : β)) : ContinuousOn (fun _ : α => (0 : β)) t)
  | insert a s ha ih =>
      have hfa : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, ContinuousOn (f i) t :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum : ContinuousOn (fun x => ∑ i ∈ s, f i x) t := ih hfs
      have hfa_sum : ContinuousOn (fun x => f a x + ∑ i ∈ s, f i x) t := hfa.add hsum
      convert hfa_sum using 1
      funext x
      rw [Finset.sum_insert ha]

set_option maxHeartbeats 800000 in
/-- Time continuity of `c_i(s)` along a solution of `trkF1_IsSolN`. -/
lemma trkF3_c_continuousOn
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    {N n : ℕ} (hN : 2 ≤ N) {b M0 : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZs : trkF1_IsSolN N ν T z0 w Z) (i : Fin n) :
    ContinuousOn (fun s : ℝ => trkF1_c φ (trkF1_a N) N E Z s i) (Icc (0 : ℝ) T) := by
  obtain ⟨CS, hCSpos, hSH⟩ := VPFPChaos.Tracking.S3.trkS3Holder_proved T C0 m κ hT hm hκ
  have htime := (hSH ν hν0 hν1 fIn W E γ hData).1
  have hC0nn : 0 ≤ C0 := by
    have h := hData.field_le 0 ⟨le_rfl, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  have hapos : 0 < trkF1_a N := VPFPChaos.Tracking.F2.trkF2_a_pos N hN
  have hKacont : Continuous (trkF1_Ka φ (trkF1_a N)) :=
    trkF3_Ka_continuous φ hφ hapos
  have hposcont : ∀ j : Fin n,
      ContinuousOn (fun s : ℝ => (Z s j).1) (Icc (0 : ℝ) T) := by
    intro j
    have h := (continuous_fst.comp (continuous_apply j : Continuous (fun z : Config n => z j))).comp_continuousOn hZs.continuousOn
    simpa [Function.comp_def] using h
  have hsumcont : ContinuousOn (fun s : ℝ => ∑ j : Fin n,
      trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1)) (Icc (0 : ℝ) T) := by
    refine trkF3_continuousOn_finset_sum (ι := Fin n) Finset.univ fun j _ => ?_
    exact hKacont.comp_continuousOn ((hposcont i).sub (hposcont j))
  have hEcont : ContinuousOn (fun s : ℝ => E s (Z s i).1) (Icc (0 : ℝ) T) :=
    trkF3_E_comp_continuousOn (E := E) (X := fun s => (Z s i).1)
      (hposcont i) hCSpos.le hC0nn htime (hData.field_lip)
  have hscale : ContinuousOn (fun s : ℝ =>
      (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1))
        (Icc (0 : ℝ) T) :=
    hsumcont.const_smul (N : ℝ)⁻¹
  have hcont : ContinuousOn (fun s : ℝ =>
      (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1)
        - E s (Z s i).1) (Icc (0 : ℝ) T) :=
    hscale.sub hEcont
  have hfun : (fun s : ℝ => trkF1_c φ (trkF1_a N) N E Z s i) =
      fun s : ℝ => (N : ℝ)⁻¹ • ∑ j : Fin n,
        trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1) - E s (Z s i).1 := by
    funext s
    unfold trkF1_c trkF1_D
    rfl
  rw [hfun]
  exact hcont


/-- The reference field at a fixed time is continuous in space. -/
lemma trkF3_E_continuous_space
    {T C0 m κ ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (fun x : Pos => E t x) := by
  have hC0nn : 0 ≤ C0 := by
    have h := hData.field_le 0 ⟨le_rfl, (show 0 ≤ T from ht.1.trans ht.2)⟩ 0
    exact (norm_nonneg _).trans h
  let M : ℝ := max C0 0 + 1
  have hMpos : 0 < M := by
    dsimp [M]
    have : 0 ≤ max C0 0 := le_max_right _ _
    linarith
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / M, by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm]
  have hlip := hData.field_lip t ht y x
  have hMle : C0 ≤ M := by
    dsimp [M]
    have : C0 ≤ max C0 0 := le_max_left _ _
    linarith
  have hbound : ‖E t y - E t x‖ ≤ M * ‖y - x‖ := by
    calc ‖E t y - E t x‖ ≤ C0 * ‖y - x‖ := hlip
      _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right hMle (norm_nonneg _)
  have hylt : ‖y - x‖ < ε / M := by
    simpa [dist_eq_norm] using hy
  have hmul : M * ‖y - x‖ < ε := by
    have := mul_lt_mul_of_pos_left hylt hMpos
    calc M * ‖y - x‖ < M * (ε / M) := this
      _ = ε := by field_simp [hMpos.ne']
  exact lt_of_le_of_lt hbound hmul

/-- A finite sum of continuous functions into an additive topological monoid is
continuous. -/
lemma trkF3_continuous_finset_sum {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  have h := trkF3_continuousOn_finset_sum (s := s) (t := (Set.univ : Set α))
    (f := f) (fun i hi => (hf i hi).continuousOn)
  simpa [continuousOn_univ] using h

end VPFPChaos.Tracking.F3
