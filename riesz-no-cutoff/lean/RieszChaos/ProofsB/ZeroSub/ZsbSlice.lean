module

public import RieszChaos.ProofsB.ZeroSub.ZsbTransport
public import RieszChaos.ProofsB.ZeroSub.ZsbLog
public import RieszChaos.Proofs.RegKernelFamily

/-! # Single-row data for existence of classical backward representatives -/
@[expose] public section

open MeasureTheory Set RieszChaos.Proofs
open scoped ContDiff

namespace RieszChaos.ProofsB

structure ZsbSlice (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  positive : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((profileTimeInterval T) ×ˢ Set.univ)
  integrable : ∀ t ∈ profileTimeInterval T, Integrable (f t)
  mass : ∀ t ∈ profileTimeInterval T, ∫ z, f t z = 1
  schwartz : UniformSchwartz T f
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z, ‖velocityScore f t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ z w,
    ‖velocityScore f t z - velocityScore f t w‖ ≤ L * phaseDist z w

structure ZsbRowFrame (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  flow : ∃ u, IsVlasovCharacteristicFamily α T u Φ
  pushes_measure : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t)
  pushes_measure_backward : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ M

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem zsb_row_frame (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (N : ℕ) :
    ZsbRowFrame α T (zsbF hα hf g N) Φ := by
  have h0 := FlatM4.pr_zero_mem_interval hf
  refine ⟨⟨f,hΦ⟩, fun _ ht => zsb_push hα hf hΦ hg N h0 ht,
    fun _ ht => zsb_push hα hf hΦ hg N ht h0, ?_⟩
  obtain ⟨D⟩ := FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨M,hM,_,h⟩ := D.deriv_bound
  refine ⟨M,hM,fun t ht z => ?_⟩
  rw [zsb_forward_eq hα hf hΦ D.frame.characteristics t ht]
  exact h t ht z

theorem ZsbSlice.contDiff_two (h : ZsbSlice α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ 2 (f t) := (h.schwartz.contDiff t ht).of_le (by norm_num)

theorem ZsbSlice.rapid_decay_two (h : ZsbSlice α T f) (n : ℕ) (_ : n ≤ 2) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C :=
  h.schwartz.bound n k

#print axioms zsb_row_frame
#print axioms ZsbSlice.contDiff_two
#print axioms ZsbSlice.rapid_decay_two

end RieszChaos.ProofsB
