module

public import ChaosF.Final.Proofs.TheJoint
public import RepulsiveChaos.Final.Example.Jet

/-! # Job U4d, lemma L2: the composed outer map along the inner flow map

`tjt_comp`: for a globally `C^3` outer map `G` with bounded derivatives, the family `(s,t) ↦ (w ↦ G(s, (φ_{s,t} w).1))`
is a `JetH` jet over the compact index `TI × TI` (weight `unitW`, Hölder exponent `0`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Index-only jets: a bounded continuous family `a i` (constant in the variable) is a jet of every order. -/
theorem tjt_index_jet {β : ℝ} {ι : Type} [TopologicalSpace ι] {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) (a : ι → W)
    (ha : Continuous a) (hb : ∃ K : ℝ, ∀ i, ‖a i‖ ≤ K) :
    JetH (unitW : V → ℝ) β m W (fun i (_ : V) => a i) := by
  cases m with
  | zero =>
    rw [JetH]
    obtain ⟨K, hK⟩ := hb
    exact ⟨ha.comp continuous_fst, ⟨K, fun i y => by simpa [unitW] using hK i⟩, 0, fun i y y' _ => by simp⟩
  | succ m =>
    rw [JetH]
    refine ⟨ha.comp continuous_fst, fun i => differentiable_const _, ⟨0, fun i y => by simp [unitW]⟩, ?_⟩
    have he : (fun (i : ι) (y : V) => fderiv ℝ (fun _ : V => a i) y) = fun _ _ => (0 : V →L[ℝ] W) := by
      funext i y
      simp
    rw [he]
    exact jet_const_unit m _

/-- Continuity of the jet map from a jet of order `m+1`. -/
theorem tjt_cont_of_jet {ι V W : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {w : V → ℝ} {β : ℝ} {m : ℕ} {g : ι → V → W}
    (h : JetH w β (m + 1) W g) : Continuous (fun p : ι × V => g p.1 p.2) := by
  rw [JetH] at h
  exact h.1

/-- L2: composition of the outer map `G` with the inner map `w ↦ (s, (φ_{s,t} w).1)`. -/
theorem tjt_comp {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {G : ℝ × Pos → Pos} (hG : ContDiff ℝ 3 G)
    (hGb : ∃ B : ℝ, ∀ j ≤ 3, ∀ p : ℝ × Pos, ‖iteratedFDeriv ℝ j G p‖ ≤ B) :
    JetH unitW 0 3 Pos (fun q : TI × TI => fun w : Phase => G ((q.1 : ℝ), (φ q.1 q.2 w).1)) := by
  obtain ⟨B, hB⟩ := hGb
  have hE0 : JetH unitW (0 : ℝ) 4 Pos (fun t : TI => E f t) :=
    jet_mono_exponent (le_refl 0) (by norm_num) 4 (the_ladder hS 4 (by norm_num)).2
  have hJ4 : JetH unitW (0 : ℝ) 4 Phase (fun q : TI × TI => fun w : Phase => φ q.1 q.2 w) :=
    the_vlasov_flow_jet hS (β := 0) (le_refl 0) (by norm_num) (by norm_num) hE0
  have hJ3 : JetH unitW (0 : ℝ) 3 Phase (fun q : TI × TI => fun w : Phase => φ q.1 q.2 w) :=
    jet_drop_pos (jet_unit_slow Phase) (le_refl 0) (by norm_num) 3 (by norm_num) hJ4
  have hA2 : JetH unitW (0 : ℝ) 3 Pos (fun q : TI × TI => fun w : Phase => (φ q.1 q.2 w).1) :=
    jet_postcomp 3 (ContinuousLinearMap.fst ℝ Pos Pos) hJ3
  have hcont1 : Continuous (fun q : TI × TI => (((q.1 : ℝ), (0 : Pos)) : ℝ × Pos)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_const
  have hbd1 : ∃ K : ℝ, ∀ q : TI × TI, ‖(((q.1 : ℝ), (0 : Pos)) : ℝ × Pos)‖ ≤ K := by
    refine ⟨2, fun q => ?_⟩
    obtain ⟨h1, h2⟩ := q.1.2
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_le (by rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hA1 : JetH unitW (0 : ℝ) 3 (ℝ × Pos)
      (fun q : TI × TI => fun _ : Phase => (((q.1 : ℝ), (0 : Pos)) : ℝ × Pos)) :=
    tjt_index_jet 3 _ hcont1 hbd1
  have hA3 : JetH unitW (0 : ℝ) 3 (ℝ × Pos) (fun q : TI × TI => fun w : Phase =>
      (ContinuousLinearMap.inr ℝ ℝ Pos) (φ q.1 q.2 w).1) :=
    jet_postcomp 3 (ContinuousLinearMap.inr ℝ ℝ Pos) hA2
  have hsum := jet_add 3 hA1 hA3
  have hφ' : JetH unitW (0 : ℝ) 3 (ℝ × Pos)
      (fun q : TI × TI => fun w : Phase => (((q.1 : ℝ), (φ q.1 q.2 w).1) : ℝ × Pos)) := by
    have he : (fun (q : TI × TI) (w : Phase) => (((q.1 : ℝ), (0 : Pos)) : ℝ × Pos) +
        (ContinuousLinearMap.inr ℝ ℝ Pos) (φ q.1 q.2 w).1) =
        (fun q w => (((q.1 : ℝ), (φ q.1 q.2 w).1) : ℝ × Pos)) := by
      funext q w
      simp
    rw [he] at hsum
    exact hsum
  obtain ⟨hcd4, ⟨K1, hK1⟩, -, -⟩ := jet_to_contDiff 4 hJ4
  have hdb : ∀ (q : TI × TI) (x : Phase), ‖fderiv ℝ (fun u : Phase => φ q.1 q.2 u) x‖ ≤ max K1 0 := by
    intro q x
    rw [← norm_iteratedFDeriv_one]
    have h := hK1 q x 1 le_rfl (by norm_num)
    simp only [unitW, mul_one] at h
    exact h.trans (le_max_left _ _)
  have hLip : ∀ (q : TI × TI) (y y' : Phase), ‖φ q.1 q.2 y - φ q.1 q.2 y'‖ ≤ max K1 0 * ‖y - y'‖ := by
    intro q y y'
    have hd : ∀ x ∈ (univ : Set Phase), DifferentiableAt ℝ (fun u : Phase => φ q.1 q.2 u) x :=
      fun x _ => (hcd4 q).differentiable (by norm_num) x
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hd (fun x _ => hdb q x) convex_univ
      (mem_univ y') (mem_univ y)
  have hdiff : ∀ (q : TI × TI) (y y' : Phase),
      ‖(((q.1 : ℝ), (φ q.1 q.2 y).1) : ℝ × Pos) - (((q.1 : ℝ), (φ q.1 q.2 y').1) : ℝ × Pos)‖ ≤
        max K1 0 * ‖y - y'‖ := by
    intro q y y'
    rw [Prod.norm_def]
    apply max_le
    · simp only [Prod.fst_sub, sub_self, norm_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    · calc ‖((φ q.1 q.2 y).1 - (φ q.1 q.2 y').1 : Pos)‖
          = ‖(φ q.1 q.2 y - φ q.1 q.2 y').1‖ := by rw [Prod.fst_sub]
        _ ≤ ‖φ q.1 q.2 y - φ q.1 q.2 y'‖ := norm_fst_le _
        _ ≤ _ := hLip q y y'
  have hL : ∃ L : ℝ, ∀ (q : TI × TI) (y y' : Phase),
      ‖(((q.1 : ℝ), (φ q.1 q.2 y).1) : ℝ × Pos) - (((q.1 : ℝ), (φ q.1 q.2 y').1) : ℝ × Pos)‖ ≤
        L * ‖y - y'‖ := ⟨max K1 0, hdiff⟩
  have htail : ∃ A : ℝ, ∀ (q : TI × TI) (y : Phase),
      unitW (((q.1 : ℝ), (φ q.1 q.2 y).1) : ℝ × Pos) ≤ A * unitW y :=
    ⟨1, fun _ _ => by simp [unitW]⟩
  have hg : JetH unitW (0 : ℝ) 3 Pos (fun (_ : Unit) => G) :=
    jet_of_contDiff_zero (jet_unit_slow (ℝ × Pos)) 3 hG
      ⟨B, fun j hj y => by simpa [unitW] using hB j hj y⟩
  have hg0 : ∃ K : ℝ, ∀ y : ℝ × Pos, ‖G y‖ ≤ K * unitW y := by
    refine ⟨B, fun y => ?_⟩
    have := hB 0 (Nat.zero_le _) y
    rw [norm_iteratedFDeriv_zero] at this
    simpa [unitW] using this
  exact jet_comp (jet_unit_slow (ℝ × Pos)) (jet_unit_slow Phase) (le_refl (0 : ℝ)) zero_le_one 3 hg hg0
    (fun _ => hφ') (tjt_cont_of_jet (m := 2) hφ') hL htail

end ChaosF.Proofs
