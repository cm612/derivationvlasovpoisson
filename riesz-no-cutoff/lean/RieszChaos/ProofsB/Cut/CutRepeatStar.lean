module

public import RieszChaos.ProofsB.Cut.CutRepeatShell
public import RieszChaos.Infra.Asymptotics

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped BigOperators

/-- Conditional assembly of the repeated-pair estimate. The good-set shell
sum incurs only the subpolynomial shell count; the bad-set moment is supplied
by the separate tail estimate. -/
theorem cut_repeat_star_conditional {X : ℕ → Type*}
    [∀ N, MeasurableSpace (X N)] {μ : ∀ N, Measure (X N)}
    {P : ∀ N, X N → ℝ} {G : ∀ N, Set (X N)} {h R : ℕ → ℝ}
    {d A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (I : ℕ → Finset ℕ)
    (hcount : StarBound (fun N => (I N).card) (fun _ => 1))
    (hP : ∀ᶠ N : ℕ in atTop, Integrable (fun x => P N x ^ 2) (μ N))
    (hG : ∀ N, MeasurableSet (G N))
    (hgood : ∀ᶠ N : ℕ in atTop,
      ∫ x in G N, P N x ^ 2 ∂μ N ≤
        ((I N).card : ℝ) ^ 2 * (A * B * (h N * R N ^ (2 * d))))
    (hbad : StarBound (fun N => ∫ x in (G N)ᶜ, P N x ^ 2 ∂μ N)
      (fun N => h N * R N ^ (2 * d))) :
    StarBound (fun N => ∫ x, P N x ^ 2 ∂μ N) (fun N => h N * R N ^ (2 * d)) := by
  let M := fun N => h N * R N ^ (2 * d)
  let c := fun N => ((I N).card : ℝ)
  have hc : StarBound (fun N => c N ^ 2) (fun _ => 1) := by
    simpa only [pow_two, one_mul] using hcount.mul hcount
  have hb : StarBound (fun N => A * B * M N) M :=
    (StarBound.refl M).const_mul (A * B)
  have hs : StarBound (fun N => c N ^ 2 * (A * B * M N)) M := by
    simpa only [one_mul] using hc.mul hb
  have hg : StarBound (fun N => ∫ x in G N, P N x ^ 2 ∂μ N) M := by
    apply hs.mono
    filter_upwards [hgood] with N hN
    have hnonneg : 0 ≤ ∫ x in G N, P N x ^ 2 ∂μ N :=
      integral_nonneg fun x => sq_nonneg _
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (hnonneg.trans hN)]
    exact hN
  apply (hg.add hbad).mono
  filter_upwards [hP] with N hPN
  rw [integral_add_compl (hG N) hPN]

end RieszChaos.ProofsB
