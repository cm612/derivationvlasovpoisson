module

public import RieszChaos.ProofsB.Mid.MidSumMultiplicity
public import RieszChaos.Estimates.MicroDefs

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 650000

/-- The translated correction Z=N^-1 Σ' (p^+−p), with the actual
A supplied as a time/phase kernel. No symmetrisation or averaging
of the shift is performed. -/
noncomputable def midRawCorrection {N : ℕ} (p : ℝ → Phase → Phase → ℝ)
    (A : ℝ → Phase → Phase → Pos) : ConfigObservable N :=
  fun s X=>(N:ℝ)⁻¹*midTripleSum (fun i j k=>
    p s ((X i).1,(X i).2+(N:ℝ)⁻¹•A s (X i) (X k)) (X j)-p s (X i) (X j))

/-- Simultaneous permutation of all particle labels preserves the
ordered distinct triple sum. -/
theorem mid_triple_label_perm {N : ℕ} (V : Fin N → Fin N → Fin N → ℝ)
    (τ : Equiv.Perm (Fin N)) :
    midTripleSum (fun i j k=>V (τ i) (τ j) (τ k))=midTripleSum V := by
  unfold midTripleSum
  refine Fintype.sum_equiv τ _ _ (fun i=>?_ )
  refine Fintype.sum_equiv τ _ _ (fun j=>?_ )
  refine Fintype.sum_equiv τ _ _ (fun k=>?_ )
  simp only [Equiv.apply_eq_iff_eq,ne_eq]

/-- The actual correction is permutation symmetric for arbitrary
p and A, even though neither kernel need be symmetric in its marks. -/
theorem mid_raw_correction_symmetric {N : ℕ} (p : ℝ → Phase → Phase → ℝ)
    (A : ℝ → Phase → Phase → Pos) (s : ℝ) (τ : Equiv.Perm (Fin N)) (X : Config N) :
    midRawCorrection p A s (X ∘ τ)=midRawCorrection p A s X := by
  unfold midRawCorrection
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>
    p s ((X (τ i)).1,(X (τ i)).2+(N:ℝ)⁻¹•A s (X (τ i)) (X (τ k))) (X (τ j))-p s (X (τ i)) (X (τ j)))=_
  exact congrArg ((N:ℝ)⁻¹*·) (mid_triple_label_perm
    (fun i j k=>p s ((X i).1,(X i).2+(N:ℝ)⁻¹•A s (X i) (X k)) (X j)-p s (X i) (X j)) τ)

/-- Joint measurability follows from joint measurability of the
actual p and A time-phase kernels. -/
theorem mid_raw_correction_measurable {N : ℕ} (p : ℝ → Phase → Phase → ℝ)
    (A : ℝ → Phase → Phase → Pos)
    (hp : Measurable (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2))
    (hA : Measurable (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2)) :
    Measurable (Function.uncurry (midRawCorrection (N:=N) p A)) := by
  have mev (i : Fin N) : Measurable (fun q : ℝ×Config N=>q.2 i) := (measurable_pi_apply i).comp measurable_snd
  have hA' (i k : Fin N) : Measurable (fun q : ℝ×Config N=>(N:ℝ)⁻¹•A q.1 (q.2 i) (q.2 k)) :=
    (measurable_const : Measurable (fun _ : ℝ×Config N=>(N:ℝ)⁻¹)).smul
      (hA.comp (measurable_fst.prodMk ((mev i).prodMk (mev k))))
  have hshift (i k : Fin N) : Measurable (fun q : ℝ×Config N=>((q.2 i).1,(q.2 i).2+(N:ℝ)⁻¹•A q.1 (q.2 i) (q.2 k))) :=
    (mev i).fst.prodMk ((mev i).snd.add (hA' i k))
  unfold midRawCorrection midTripleSum Function.uncurry
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>
    Finset.measurable_sum _ (fun k _=>by
      split_ifs with h
      · exact (hp.comp (measurable_fst.prodMk ((hshift i k).prodMk (mev j)))).sub
          (hp.comp (measurable_fst.prodMk ((mev i).prodMk (mev j))))
      · exact measurable_const))))

end RieszChaos.ProofsB
