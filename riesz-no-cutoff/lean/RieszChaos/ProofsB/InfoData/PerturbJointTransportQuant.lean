module
public import RieszChaos.ProofsB.InfoData.PerturbWeightedTopComp
public import RieszChaos.ProofsB.InfoData.PerturbWeightedTransport

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- The density pullback costs a fixed multiplicative constant and
a linear term in the highest joint flow derivative. This is the
same-order recurrence for the weighted Picard norm. -/
theorem w1_joint_transport_top {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (k : ℕ) (hk : 2≤k) (s : Set P) (hs : IsOpen s)
    (f : P×Phase→ℝ) (Ψ : P×Phase→P×Phase)
    (hf : ContDiffOn ℝ k f (s×ˢ univ))
    (hΨ : ContDiffOn ℝ k Ψ (s×ˢ univ))
    (hmap : MapsTo Ψ (s×ˢ univ) (s×ˢ univ))
    {A D B : ℝ} (hA : 0≤A) (hD : 1≤D) (hAD : A≤D) (hB : 0≤B)
    (hinit : ∀ j≤k,∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ j f q‖≤A)
    (hlo : ∀ q : P×Phase,q.1∈s→∀ j : ℕ,1≤j→j<k→‖iteratedFDeriv ℝ j Ψ q‖≤D)
    (hcomp : ∀ q : P×Phase,q.1∈s→japaneseBracket q.2≤B*japaneseBracket (Ψ q).2) :
    ∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ k (f∘Ψ) q‖≤
      B^10*((Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1))*
        (1+‖iteratedFDeriv ℝ k Ψ q‖+A) := by
  intro q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hq' : q∈U := ⟨hq,mem_univ _⟩
  have hΨq : Ψ q∈U := hmap hq'
  have H := w1_weighted_comp_linear_top hk q (hΨ.contDiffAt (hU.mem_nhds hq'))
    (hf.contDiffAt (hU.mem_nhds hΨq)) (japaneseBracket (Ψ q).2^10) D A
    (pow_pos (japaneseBracket_pos _) _) hD hA hAD (hlo q hq)
    (fun j hj hjk=>hinit j hjk _ hΨq.1)
  have hweight : japaneseBracket q.2^10≤B^10*japaneseBracket (Ψ q).2^10 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos q.2).le (hcomp q hq) _
  calc
    _ ≤ (B^10*japaneseBracket (Ψ q).2^10)*‖iteratedFDeriv ℝ k (f∘Ψ) q‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = B^10*(japaneseBracket (Ψ q).2^10*‖iteratedFDeriv ℝ k (f∘Ψ) q‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

/-- First-order counterpart; the phase/parameter transport is linear
in the first jet, as required before starting the higher-order ladder. -/
theorem w1_joint_transport_first {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (s : Set P) (hs : IsOpen s) (f : P×Phase→ℝ) (Ψ : P×Phase→P×Phase)
    (hf : ContDiffOn ℝ 1 f (s×ˢ univ))
    (hΨ : ContDiffOn ℝ 1 Ψ (s×ˢ univ))
    (hmap : MapsTo Ψ (s×ˢ univ) (s×ˢ univ))
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hinit : ∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ 1 f q‖≤A)
    (hcomp : ∀ q : P×Phase,q.1∈s→japaneseBracket q.2≤B*japaneseBracket (Ψ q).2) :
    ∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ 1 (f∘Ψ) q‖≤
      B^10*A*‖iteratedFDeriv ℝ 1 Ψ q‖ := by
  intro q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hq' : q∈U := ⟨hq,mem_univ _⟩
  have hΨq : Ψ q∈U := hmap hq'
  have hweight : japaneseBracket q.2^10≤B^10*japaneseBracket (Ψ q).2^10 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos q.2).le (hcomp q hq) _
  have H := w1_weighted_comp_first q
    ((hΨ.contDiffAt (hU.mem_nhds hq')).differentiableAt (by norm_num))
    ((hf.contDiffAt (hU.mem_nhds hΨq)).differentiableAt (by norm_num))
    (japaneseBracket (Ψ q).2^10) A (by positivity)
    (by simpa only [norm_iteratedFDeriv_one] using hinit (Ψ q) hΨq.1)
  simp only [norm_iteratedFDeriv_one]
  calc
    _ ≤ (B^10*japaneseBracket (Ψ q).2^10)*‖fderiv ℝ (f∘Ψ) q‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = B^10*(japaneseBracket (Ψ q).2^10*‖fderiv ℝ (f∘Ψ) q‖) := by ring
    _ ≤ B^10*(A*‖fderiv ℝ Ψ q‖) := mul_le_mul_of_nonneg_left H (pow_nonneg hB 10)
    _ = _ := by ring

end RieszChaos.ProofsB
