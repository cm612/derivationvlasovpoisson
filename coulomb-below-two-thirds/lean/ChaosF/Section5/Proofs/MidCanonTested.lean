module
public import ChaosF.Section5.Proofs.MidCanonStepTest
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory
open scoped ENNReal

/-- Uniform local tests of the canonical endpoint and time-average
claims. The reference tests are made only at issuing times. -/
theorem mid_canon_tested (T a : ℝ) (hT : 0<T) :
    ∃ N₀ : ℕ,∀ E : Env,∀ pad Cf cf : ℝ,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ Q : ℝ→Config N→Prop,
      (∀ t∈Icc 0 T,∃ G : Set (Config N),SampleGood (a+3) 1 (productLaw E.f t N) G ∧ ∀ w∈G,Q t w) →
      Tested (N:=N) E a 17 (fun Z te=>
        (∀ j<nSteps (innerLen T N) te,∀ back,∀ k : Fin (N^10+1),let I := fdiffCanon T N te j
          Q (midBTime I k) (I.ref E Z back (midBTime I k))) ∧
        Q 0 (Z 0) ∧ Q te (Z te)) := by
  obtain ⟨Ng,hGrid⟩ := mid_grid_local T (a+1) hT
  obtain ⟨No,hObs⟩ := mid_obs_local T (a+1) hT
  obtain ⟨Ns,hStep⟩ := mid_canon_step_test (a+1+1)
  refine ⟨Ng+No+Ns,?_⟩
  intro E pad Cf cf hE hET N hNN hN Q hQ
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  let P (I : Step N) (back : Bool) (w : Config N) := ∀ k : Fin (N^10+1),
    Q (midBTime I k) (fun i=>I.path E back (midBTime I k) (w i))
  have hfixed (I : Step N) (hI : I.Inner) (ht : I.InTime T) (back : Bool) :
      ∃ G : Set (Config N),SampleGood (a+1+1) 1 (productLaw E.f (I.from' back) N) G ∧ ∀ w∈G,P I back w := by
    apply hStep E pad Cf cf hE N (by omega) hN I hI (hET.symm ▸ ht) back Q
    intro t ht'
    have h := hQ t ⟨ht.start.trans ht'.1,ht'.2.trans ht.stop⟩
    rwa [show a+1+1+1=a+3 by ring]
  have hG := hGrid E hET N (by omega) hN P hfixed
  have hO := hObs E hET N (by omega) hN Q (by
    intro t ht
    obtain ⟨G,hG,hGw⟩ := hQ t ht
    have hg : SampleGood (a+1+1) 1 (productLaw E.f t N) G := ⟨hG.1,by
      have h := hG.2
      rw [one_mul] at h ⊢
      exact h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hp])))⟩
    exact ⟨G,hg,hGw⟩)
  exact tested_and_proof hN (a:=a) (a':=a+1) le_rfl hG hO hp

def MidCanonCert {N : ℕ} (canon : ℝ→Config N→Finset (Fin N)) (P B : ℝ→Phase→Phase→ℝ)
    (Λ C' : ℝ) (m' : ℕ) (d t : ℝ) (w : Config N) : Prop :=
  (((canon t w)ᶜ.card:ℝ)≤Λ*likelihoodScale N) ∧
  |pairSum (canon t w) (P t) w|≤(N:ℝ)^(-d)*(likelihoodScale N*scTau N) ∧
  (∀ S⊆canon t w,(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N→
    |pairSum S (P t) w-pairSum (canon t w) (P t) w|≤(N:ℝ)^(-d)*(likelihoodScale N*scH N)) ∧
  ∀ S : Finset (Fin N),(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N→
    |pairSum S (B t) w|≤(N:ℝ)^(-d)*likelihoodScale N

end ChaosF.Proofs
