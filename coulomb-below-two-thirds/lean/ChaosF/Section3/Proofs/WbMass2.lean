module

public import ChaosF.Section3.Proofs.WbDefs
public import ChaosF.Section3.Proofs.VelC4

/-! # Part F, Section 3: generic telescoping and piecewise integrability (FILE WbMass2, prefix `wb_`)

Copies of the telescoping identity (`mx_b1`, `mx_b2`, with the lower bound of the entry times
weakened to `0 ≤ e i`) and of the integrability of finite sums of indicators of continuous functions. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work MeasureTheory Set Finset Filter Topology
open Classical

/-- The full acceleration of particle `l` at time `u` (the velocity equation of `Sparse.IsSystem` with `f = 0`). -/
noncomputable def wb_acc {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (c : ℝ) (γ : ℝ → Config N) (u : ℝ) (l : Fin N) : Pos :=
  c • ∑ j ∈ Finset.univ.erase l, coreForce ζ ε ((γ u l).1 - (γ u j).1)

/-- The integral of an indicator of `Ico e q` over `[0, t]` is the integral over `[e, q]`. -/
lemma wb_ind_Ico {g : ℝ → ℝ} {t e q : ℝ} (he : 0 ≤ e) (heq : e ≤ q) (hq : q ≤ t) :
    ∫ u in (0 : ℝ)..t, (Ico e q).indicator g u = ∫ u in e..q, g u := by
  have ht : 0 ≤ t := he.trans (heq.trans hq)
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le heq,
    setIntegral_indicator measurableSet_Ico]
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (t := {e}) ?_ (measure_singleton e)
    rintro x ⟨hxs, hxt⟩
    have hxe : e ≤ x := hxs.2.1
    have hxle : x ≤ e := by
      by_contra hc
      exact hxt ⟨not_le.1 hc, hxs.2.2.le⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm hxle hxe)
  · refine measure_mono_null (t := {q}) ?_ (measure_singleton q)
    rintro x ⟨hxt, hxs⟩
    have hxq : x ≤ q := hxt.2
    have hxeq : x = q := by
      by_contra hne
      have hlt : x < q := lt_of_le_of_ne hxq hne
      exact hxs ⟨⟨by linarith [hxt.1], by linarith⟩, hxt.1.le, hlt⟩
    exact Set.mem_singleton_iff.mpr hxeq

/-- An indicator of an integrable function is integrable on `[0, T]`. -/
lemma wb_ind_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {T : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hg : IntervalIntegrable g volume 0 T) :
    IntervalIntegrable (s.indicator g) volume 0 T :=
  ⟨hg.1.indicator hs, hg.2.indicator hs⟩

/-- A function continuous on `[0, T]` (with `0 ≤ T`) is interval integrable there. -/
lemma wb_cont_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) : IntervalIntegrable g volume 0 T :=
  hg.intervalIntegrable_of_Icc hT

/-- A finite sum of interval integrable functions is interval integrable. -/
lemma wb_sum_int {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (s : Finset ι)
    (f : ι → ℝ → E) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume 0 T := by
  have h2 := IntervalIntegrable.sum s h
  have e : (∑ i ∈ s, f i) = fun u => ∑ i ∈ s, f i u := by
    funext u
    exact Finset.sum_apply u s f
  rw [e] at h2
  exact h2

/-- Fundamental theorem of calculus on `[a, b] ⊆ [0, T]` for a function differentiable on `(0, T)`. -/
lemma wb_ftc {T : ℝ} {φ φ' : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 T))
    (hd : ∀ u ∈ Ioo 0 T, HasDerivAt φ (φ' u) u) (hi : IntervalIntegrable φ' volume 0 T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ u in a..b, φ' u = φ b - φ a := by
  have hT : a ≤ T := hab.trans hb
  have h0 : a ∈ uIcc 0 T := Set.mem_uIcc.2 (Or.inl ⟨ha, hT⟩)
  have h1 : b ∈ uIcc 0 T := Set.mem_uIcc.2 (Or.inl ⟨ha.trans hab, hb⟩)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.mono (Icc_subset_Icc ha hb))
    (fun x hx => hd x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩) ?_
  exact hi.mono_set (Set.uIcc_subset_uIcc h0 h1)

/-- One pair: the integral of the indicator of `[e, q)` is the increment of `φ`. -/
lemma wb_pair {T : ℝ} {φ φ' : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 T))
    (hd : ∀ u ∈ Ioo 0 T, HasDerivAt φ (φ' u) u) (hi : IntervalIntegrable φ' volume 0 T)
    {e q : ℝ} (he : 0 ≤ e) (heq : e ≤ q) (hq : q ≤ T) :
    ∫ u in (0 : ℝ)..T, (Ico e q).indicator φ' u = φ q - φ e := by
  rw [wb_ind_Ico he heq hq, wb_ftc hc hd hi he heq hq]

/-- The integrand of the telescoping identity is a finite sum of indicators, hence integrable. -/
theorem wb_b1_int {ι κ : Type*} (I : Finset ι) (S : Finset κ) (T : ℝ)
    (e : ι → ℝ) (τ : κ → ℝ) (φ' : ι → κ → ℝ → ℝ)
    (hi : ∀ i ∈ I, ∀ j ∈ S, IntervalIntegrable (φ' i j) volume 0 T)
    (he : ∀ i ∈ I, 0 ≤ e i) :
    IntervalIntegrable (fun u => ∑ i ∈ I.filter (fun i => e i ≤ u), ∑ j ∈ S.filter (fun j => u < τ j), φ' i j u)
      volume 0 T := by
  have hpt : (fun u : ℝ => ∑ i ∈ I.filter (fun i => e i ≤ u), ∑ j ∈ S.filter (fun j => u < τ j), φ' i j u) =
      fun u => ∑ i ∈ I, ∑ j ∈ S, (Ico (e i) (τ j)).indicator (φ' i j) u := by
    funext u
    simp only [Finset.sum_filter, Set.indicator_apply, Set.mem_Ico]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h1 : e i ≤ u <;> simp [h1]
  rw [hpt]
  refine wb_sum_int I _ (fun i hi' => wb_sum_int S _ (fun j hj => ?_))
  exact wb_ind_int measurableSet_Ico (hi i hi' j hj)

/-- b1: the telescoping identity of a finite family of functions piecewise `C¹` on `[0, T]`. -/
theorem wb_b1 {ι κ : Type*} (I : Finset ι) (S : Finset κ) (T : ℝ)
    (e : ι → ℝ) (τ : κ → ℝ) (φ φ' : ι → κ → ℝ → ℝ)
    (hc : ∀ i ∈ I, ∀ j ∈ S, ContinuousOn (φ i j) (Icc 0 T))
    (hd : ∀ i ∈ I, ∀ j ∈ S, ∀ u ∈ Ioo 0 T, HasDerivAt (φ i j) (φ' i j u) u)
    (hi : ∀ i ∈ I, ∀ j ∈ S, IntervalIntegrable (φ' i j) volume 0 T)
    (he : ∀ i ∈ I, 0 ≤ e i) (hτ : ∀ j ∈ S, τ j ∈ Icc 0 T) :
    ∑ j ∈ S, ∑ i ∈ I.filter (fun i => e i ≤ τ j), (φ i j (τ j) - φ i j (e i)) =
      ∫ u in (0 : ℝ)..T, ∑ i ∈ I.filter (fun i => e i ≤ u), ∑ j ∈ S.filter (fun j => u < τ j), φ' i j u := by
  have hpair : ∀ i ∈ I, ∀ j ∈ S, ∫ u in (0 : ℝ)..T, (Ico (e i) (τ j)).indicator (φ' i j) u =
      if e i ≤ τ j then φ i j (τ j) - φ i j (e i) else 0 := by
    intro i hi' j hj
    by_cases h : e i ≤ τ j
    · rw [if_pos h]
      exact wb_pair (hc i hi' j hj) (hd i hi' j hj) (hi i hi' j hj) (he i hi') h (hτ j hj).2
    · rw [if_neg h]
      have hz : (Ico (e i) (τ j)).indicator (φ' i j) = fun _ => 0 := by
        funext u
        exact Set.indicator_of_notMem (fun hu : u ∈ Ico (e i) (τ j) => h (hu.1.trans (le_of_lt hu.2))) _
      rw [hz, intervalIntegral.integral_zero]
  have hint : ∀ i ∈ I, ∀ j ∈ S, IntervalIntegrable ((Ico (e i) (τ j)).indicator (φ' i j)) volume 0 T :=
    fun i hi' j hj => wb_ind_int measurableSet_Ico (hi i hi' j hj)
  have hpt : ∀ u : ℝ, ∑ i ∈ I.filter (fun i => e i ≤ u), ∑ j ∈ S.filter (fun j => u < τ j), φ' i j u =
      ∑ i ∈ I, ∑ j ∈ S, (Ico (e i) (τ j)).indicator (φ' i j) u := by
    intro u
    simp only [Finset.sum_filter, Set.indicator_apply, Set.mem_Ico]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h1 : e i ≤ u <;> simp [h1]
  have hL : ∑ j ∈ S, ∑ i ∈ I.filter (fun i => e i ≤ τ j), (φ i j (τ j) - φ i j (e i)) =
      ∑ i ∈ I, ∑ j ∈ S, ∫ u in (0 : ℝ)..T, (Ico (e i) (τ j)).indicator (φ' i j) u := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i hi' => Finset.sum_congr rfl (fun j hj => (hpair i hi' j hj).symm))
  have hin : ∀ i ∈ I, ∫ x in (0 : ℝ)..T, ∑ j ∈ S, (Ico (e i) (τ j)).indicator (φ' i j) x =
      ∑ j ∈ S, ∫ x in (0 : ℝ)..T, (Ico (e i) (τ j)).indicator (φ' i j) x :=
    fun i hi' => intervalIntegral.integral_finsetSum (fun j hj => hint i hi' j hj)
  have hsplit : ∫ x in (0 : ℝ)..T, ∑ i ∈ I, ∑ j ∈ S, (Ico (e i) (τ j)).indicator (φ' i j) x =
      ∑ i ∈ I, ∫ x in (0 : ℝ)..T, ∑ j ∈ S, (Ico (e i) (τ j)).indicator (φ' i j) x :=
    intervalIntegral.integral_finsetSum (fun i hi' => wb_sum_int S _ (fun j hj => hint i hi' j hj))
  rw [hL, intervalIntegral.integral_congr (fun u _ => hpt u), hsplit]
  exact Finset.sum_congr rfl (fun i hi' => (hin i hi').symm)

/-- Sum over ordered pairs of a finite set: `∑_{i ≠ l} g i l` as a sum over `i < l`. -/
lemma wb_pair_sum {ι M : Type*} [LinearOrder ι] [AddCommMonoid M] (B : Finset ι) (g : ι → ι → M) :
    ∑ i ∈ B, ∑ l ∈ B.erase i, g i l = ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), (g i l + g l i) := by
  have hL : ∀ i ∈ B, ∑ l ∈ B.erase i, g i l =
      ∑ l ∈ B, (if i < l then g i l else 0) + ∑ l ∈ B, (if l < i then g i l else 0) := by
    intro i _
    rw [← Finset.sum_add_distrib, ← Finset.filter_ne' B i, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rcases lt_trichotomy i l with h | h | h
    · simp [h, h.ne', not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne, not_lt.2 h.le]
  have hR : ∀ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), (g i l + g l i) =
      ∑ l ∈ B, (if i < l then g i l else 0) + ∑ l ∈ B, (if i < l then g l i else 0) := by
    intro i _
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs <;> simp
  have hcomm : ∑ i ∈ B, ∑ l ∈ B, (if i < l then g l i else 0) =
      ∑ i ∈ B, ∑ l ∈ B, (if l < i then g i l else 0) := Finset.sum_comm
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  simp only [Finset.sum_add_distrib]
  rw [hcomm]

/-- The balance of the internal forces, for one family of coefficients (telescoping over pairs). -/
lemma wb_b2_abs {ι E' : Type*} [LinearOrder ι] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (B : Finset ι) (M : ι → ι → E' →L[ℝ] ℝ) (F : ι → ι → E') (hF : ∀ i l, F l i = -F i l) :
    ∑ i ∈ B, M i i (∑ l ∈ B.erase i, F i l) =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), ((M l i - M l l) (F i l) + (M i i - M l i) (F i l)) := by
  simp only [map_sum]
  refine (wb_pair_sum B (fun i l => M i i (F i l))).trans (Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun l _ => ?_)))
  have e1 : ∀ (A B : E' →L[ℝ] ℝ) (x : E'), (A - B) x = A x - B x := fun A B x => rfl
  rw [hF l i]
  simp only [map_neg, e1]
  abel

/-- b2: the internal and external parts of the force on the current set (algebra). -/
theorem wb_b2 {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (G : Phase → ℝ) (B : Finset (Fin N)) (Z : Config N) (c : ℝ) :
    ∑ i ∈ B, fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
        (c • ∑ l ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z l).1)) =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l),
        ((fderiv ℝ (fun v => G ((Z l).1, v)) (Z i).2 - fderiv ℝ (fun v => G ((Z l).1, v)) (Z l).2)
          (c • coreForce ζ ε ((Z i).1 - (Z l).1)) +
         (fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2 - fderiv ℝ (fun v => G ((Z l).1, v)) (Z i).2)
          (c • coreForce ζ ε ((Z i).1 - (Z l).1))) +
      ∑ i ∈ B, fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
        (c • ∑ l ∈ Finset.univ.filter (fun l => l ∉ B ∧ l ≠ i), coreForce ζ ε ((Z i).1 - (Z l).1)) := by
  have hF : ∀ i l : Fin N, c • coreForce ζ ε ((Z l).1 - (Z i).1) =
      -(c • coreForce ζ ε ((Z i).1 - (Z l).1)) := by
    intro i l
    rw [← neg_sub (Z i).1 (Z l).1, vlc_coreForce_neg, smul_neg]
  have hsplit : ∑ i ∈ B, fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
        (∑ l ∈ Finset.univ.erase i, c • coreForce ζ ε ((Z i).1 - (Z l).1)) =
      ∑ i ∈ B, (fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
          (∑ l ∈ B.erase i, c • coreForce ζ ε ((Z i).1 - (Z l).1)) +
        fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
          (∑ l ∈ Finset.univ.filter (fun l => l ∉ B ∧ l ≠ i), c • coreForce ζ ε ((Z i).1 - (Z l).1))) :=
    Finset.sum_congr rfl (fun i _ => by
      rw [vlc_split_sum B i (fun l => c • coreForce ζ ε ((Z i).1 - (Z l).1)), map_add])
  simp only [Finset.smul_sum]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  exact wb_b2_abs B (fun i i' => fderiv ℝ (fun v => G ((Z i).1, v)) (Z i').2)
    (fun i l => c • coreForce ζ ε ((Z i).1 - (Z l).1)) hF

end ChaosF.Proofs
