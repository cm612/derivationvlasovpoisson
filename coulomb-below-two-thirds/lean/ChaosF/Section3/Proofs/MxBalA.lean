module

public import ChaosF.Section3.Proofs.VelC1
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import ChaosF.Section3.Proofs.VelC4

/-! # Part F, Section 3: balance of a sum over the current set, first file (FILE MxBalA, prefix `mx_`)

Statement b1: a scalar telescoping identity. For each pair (i, j) of a finite family of functions
`φ i j`, piecewise `C¹` on `[0, T]` (exceptional finite set `J`), the sum over pairs with `e i ≤ τ j`
of the increments `φ i j (τ j) - φ i j (e i)` is the time integral of the derivatives over the
pairs which are active at time `u` (`e i ≤ u < τ j`). -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The integral of an indicator of `Ico e q` over `[0, t]` is the integral over `[e, q]`. -/
lemma mx_ind_Ico {g : ℝ → ℝ} {t e q : ℝ} (he : 0 ≤ e) (heq : e ≤ q) (hq : q ≤ t) :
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
lemma mx_ind_int {g : ℝ → ℝ} {T : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : IntervalIntegrable g volume 0 T) : IntervalIntegrable (s.indicator g) volume 0 T :=
  ⟨hg.1.indicator hs, hg.2.indicator hs⟩

/-- Fundamental theorem of calculus for a function which is differentiable off a finite set. -/
lemma mx_ftc {T : ℝ} {φ φ' : ℝ → ℝ} {J : Finset ℝ} (hc : ContinuousOn φ (Icc 0 T))
    (hd : ∀ u ∈ Ioo 0 T, u ∉ J → HasDerivAt φ (φ' u) u) (hi : IntervalIntegrable φ' volume 0 T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ u in a..b, φ' u = φ b - φ a := by
  have hT : a ≤ T := hab.trans hb
  have h0 : a ∈ uIcc 0 T := Set.mem_uIcc.2 (Or.inl ⟨ha, hT⟩)
  have h1 : b ∈ uIcc 0 T := Set.mem_uIcc.2 (Or.inl ⟨ha.trans hab, hb⟩)
  refine integral_eq_of_hasDerivAt_off_countable_of_le φ φ' hab (s := (J : Set ℝ))
    (Finset.countable_toSet J) (hc.mono (Icc_subset_Icc ha hb))
    (fun x hx => hd x ⟨lt_of_le_of_lt ha hx.1.1, lt_of_lt_of_le hx.1.2 hb⟩ hx.2) ?_
  exact hi.mono_set (Set.uIcc_subset_uIcc h0 h1)

/-- One pair: the integral of the indicator of `[e, q)` is the increment of `φ`. -/
lemma mx_pair {T : ℝ} {φ φ' : ℝ → ℝ} {J : Finset ℝ} (hc : ContinuousOn φ (Icc 0 T))
    (hd : ∀ u ∈ Ioo 0 T, u ∉ J → HasDerivAt φ (φ' u) u) (hi : IntervalIntegrable φ' volume 0 T)
    {e q : ℝ} (he : 0 ≤ e) (heq : e ≤ q) (hq : q ≤ T) :
    ∫ u in (0 : ℝ)..T, (Ico e q).indicator φ' u = φ q - φ e := by
  rw [mx_ind_Ico he heq hq, mx_ftc hc hd hi he heq hq]

/-- A finite sum of interval integrable functions is interval integrable. -/
lemma mx_sum_int {ι : Type*} {T : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume 0 T := by
  have h2 := IntervalIntegrable.sum s h
  have e : (∑ i ∈ s, f i) = fun u => ∑ i ∈ s, f i u := by
    funext u
    exact Finset.sum_apply u s f
  rw [e] at h2
  exact h2

/-- b1: the telescoping identity of a finite family of piecewise `C¹` functions. -/
theorem mx_b1 {ι κ : Type*} (I : Finset ι) (S : Finset κ) (T : ℝ) (J : Finset ℝ)
    (e : ι → ℝ) (τ : κ → ℝ) (φ φ' : ι → κ → ℝ → ℝ)
    (hc : ∀ i ∈ I, ∀ j ∈ S, ContinuousOn (φ i j) (Icc 0 T))
    (hd : ∀ i ∈ I, ∀ j ∈ S, ∀ u ∈ Ioo 0 T, u ∉ J → HasDerivAt (φ i j) (φ' i j u) u)
    (hi : ∀ i ∈ I, ∀ j ∈ S, IntervalIntegrable (φ' i j) volume 0 T)
    (he : ∀ i ∈ I, e i ∈ Icc 0 T) (hτ : ∀ j ∈ S, τ j ∈ Icc 0 T) :
    ∑ j ∈ S, ∑ i ∈ I.filter (fun i => e i ≤ τ j), (φ i j (τ j) - φ i j (e i)) =
      ∫ u in (0 : ℝ)..T, ∑ i ∈ I.filter (fun i => e i ≤ u), ∑ j ∈ S.filter (fun j => u < τ j), φ' i j u := by
  have hpair : ∀ i ∈ I, ∀ j ∈ S, ∫ u in (0 : ℝ)..T, (Ico (e i) (τ j)).indicator (φ' i j) u =
      if e i ≤ τ j then φ i j (τ j) - φ i j (e i) else 0 := by
    intro i hi' j hj
    by_cases h : e i ≤ τ j
    · rw [if_pos h]
      exact mx_pair (hc i hi' j hj) (hd i hi' j hj) (hi i hi' j hj) (he i hi').1 h (hτ j hj).2
    · rw [if_neg h]
      have hz : (Ico (e i) (τ j)).indicator (φ' i j) = fun _ => 0 := by
        funext u
        exact Set.indicator_of_notMem (fun hu : u ∈ Ico (e i) (τ j) => h (hu.1.trans (le_of_lt hu.2))) _
      rw [hz, intervalIntegral.integral_zero]
  have hint : ∀ i ∈ I, ∀ j ∈ S, IntervalIntegrable ((Ico (e i) (τ j)).indicator (φ' i j)) volume 0 T :=
    fun i hi' j hj => mx_ind_int measurableSet_Ico (hi i hi' j hj)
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
    intervalIntegral.integral_finsetSum (fun i hi' => mx_sum_int S _ (fun j hj => hint i hi' j hj))
  rw [hL, intervalIntegral.integral_congr (fun u _ => hpt u), hsplit]
  exact Finset.sum_congr rfl (fun i hi' => (hin i hi').symm)

/-- Sum over ordered pairs of a finite set: `∑_{i ≠ l} g i l` as a sum over `i < l`. -/
lemma mx_pair_sum {ι M : Type*} [LinearOrder ι] [AddCommMonoid M] (B : Finset ι) (g : ι → ι → M) :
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
lemma mx_b2_abs {ι Pos : Type*} [LinearOrder ι] [NormedAddCommGroup Pos] [NormedSpace ℝ Pos]
    (B : Finset ι) (M : ι → ι → Pos →L[ℝ] ℝ) (F : ι → ι → Pos) (hF : ∀ i l, F l i = -F i l) :
    ∑ i ∈ B, M i i (∑ l ∈ B.erase i, F i l) =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), ((M l i - M l l) (F i l) + (M i i - M l i) (F i l)) := by
  simp only [map_sum]
  refine (mx_pair_sum B (fun i l => M i i (F i l))).trans (Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun l _ => ?_)))
  have e1 : ∀ (A B : Pos →L[ℝ] ℝ) (x : Pos), (A - B) x = A x - B x := fun A B x => rfl
  rw [hF l i]
  simp only [map_neg, e1]
  abel

/-- b2: the internal and external parts of the force on the current set (algebra). -/
theorem mx_b2 {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (G : Phase → ℝ) (B : Finset (Fin N)) (Z : Config N) :
    ∑ i ∈ B, fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
        (charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z l).1)) =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l),
        ((fderiv ℝ (fun v => G ((Z l).1, v)) (Z i).2 - fderiv ℝ (fun v => G ((Z l).1, v)) (Z l).2)
          (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) +
         (fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2 - fderiv ℝ (fun v => G ((Z l).1, v)) (Z i).2)
          (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))) +
      ∑ i ∈ B, fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
        (charge N • ∑ l ∈ Finset.univ.filter (fun l => l ∉ B ∧ l ≠ i), coreForce ζ ε ((Z i).1 - (Z l).1)) := by
  have hF : ∀ i l : Fin N, charge N • coreForce ζ ε ((Z l).1 - (Z i).1) =
      -(charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) := by
    intro i l
    rw [← neg_sub (Z i).1 (Z l).1, vlc_coreForce_neg, smul_neg]
  have hsplit : ∑ i ∈ B, fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
        (∑ l ∈ Finset.univ.erase i, charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) =
      ∑ i ∈ B, (fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
          (∑ l ∈ B.erase i, charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) +
        fderiv ℝ (fun v => G ((Z i).1, v)) (Z i).2
          (∑ l ∈ Finset.univ.filter (fun l => l ∉ B ∧ l ≠ i), charge N • coreForce ζ ε ((Z i).1 - (Z l).1))) :=
    Finset.sum_congr rfl (fun i _ => by
      rw [vlc_split_sum B i (fun l => charge N • coreForce ζ ε ((Z i).1 - (Z l).1)), map_add])
  simp only [Finset.smul_sum]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  exact mx_b2_abs B (fun i i' => fderiv ℝ (fun v => G ((Z i).1, v)) (Z i').2)
    (fun i l => charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) hF

end Proofs

end ChaosF
