module

public import RieszChaos.ProofsB.Cut.CutRepeatGoodTail
public import RieszChaos.ProofsB.Cut.CutRepeatGoodMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- Upgrade a fixed-start-time good-set repeated-pair estimate to the
unrestricted law. S3 supplies the complement probability. -/
theorem cut_repeat_from_good_conditional {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hf : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {s : ℝ} (hs : s ∈ Icc 0 T)
    {P : ∀ N, Config N → ℝ} {C e : ℝ} (hC : 0 ≤ C)
    (hP : ∀ᶠ N : ℕ in atTop, ∀ Z, |P N Z| ≤ C * (N : ℝ) ^ e)
    (hi : ∀ᶠ N : ℕ in atTop, Integrable (fun Z => P N Z ^ 2) (productLaw f s N))
    (hg : StarBound (fun N => ∫ Z in {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z},
        P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ)))) :
    StarBound (fun N => ∫ Z, P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
  let G := fun N => {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}
  have ht : StarBound (fun N => ∫ Z in (G N)ᶜ, P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) :=
    cut_repeat_good_tail_conditional hα hrow hd hf hframe hχ hs hC hP
  have hg' : StarBound (fun N => ∫ Z in G N, P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := hg
  apply (hg'.add ht).mono
  filter_upwards [hi] with N hN
  have hm : MeasurableSet (G N) := cut_repeat_good_meas hα hf.toC2 hχ hrow flow hs N
  rw [integral_add_compl hm hN]

end RieszChaos.ProofsB
