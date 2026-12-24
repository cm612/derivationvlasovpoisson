module
public import ChaosF.Section4.FrameDefs
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem confidence_two {a a' p : ℝ} (ha : a+1≤a') (hp : 1≤p) :
    ENNReal.ofReal (Real.exp (-a'*p)) + ENNReal.ofReal (Real.exp (-a'*p)) ≤
      ENNReal.ofReal (Real.exp (-a*p)) := by
  rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have he : -a'*p ≤ -a*p-1 := by nlinarith [mul_le_mul_of_nonneg_right ha (show 0≤p by linarith)]
  have h2 : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc
    _ = 2*Real.exp (-a'*p) := by ring
    _ ≤ Real.exp 1*Real.exp (-a*p-1) := mul_le_mul h2 (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem tested_and_proof {N : ℕ} (hN : 2 ≤ N) {E : Env} {a a' : ℝ} (ha : a + 1 ≤ a') {mt mt' : ℕ}
    {Q Q' : (ℝ → Config N) → ℝ → Prop} (h : Tested E a' mt Q) (h' : Tested E a' mt' Q')
    (hp : 1 ≤ likelihoodScale N) : Tested E a (max mt mt' + 1) (fun Z te => Q Z te ∧ Q' Z te) := by
  classical
  obtain ⟨T,G,hcard,htest,hQ⟩ := h
  obtain ⟨T',G',hcard',htest',hQ'⟩ := h'
  let H := fun s => (if s∈T then G s else univ) ∩ (if s∈T' then G' s else univ)
  refine ⟨T∪T',H,?_,?_,?_⟩
  · have hn : (2:ℝ)≤N := by exact_mod_cast hN
    have h1 : (T.card:ℝ)≤(N:ℝ)^max mt mt' := hcard.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    have h2 : (T'.card:ℝ)≤(N:ℝ)^max mt mt' := hcard'.trans (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
    calc
      _ ≤ (T.card:ℝ)+(T'.card:ℝ) := by exact_mod_cast Finset.card_union_le T T'
      _ ≤ 2*(N:ℝ)^max mt mt' := by linarith
      _ ≤ (N:ℝ)^max mt mt'*(N:ℝ) := by rw [mul_comm]; gcongr
      _ = _ := by rw [pow_succ]
  · intro s hs
    have hsT : s∈Icc 0 E.T := by
      rcases Finset.mem_union.mp hs with hs|hs
      · exact (htest s hs).1
      · exact (htest' s hs).1
    refine ⟨hsT,?_⟩
    let μ := productLaw E.f s N
    let A := if s∈T then G s else univ
    let A' := if s∈T' then G' s else univ
    have hA : SampleGood a' 1 μ A := by
      dsimp [A]
      split
      · exact (htest s ‹s∈T›).2
      · exact ⟨MeasurableSet.univ,by simp⟩
    have hA' : SampleGood a' 1 μ A' := by
      dsimp [A']
      split
      · exact (htest' s ‹s∈T'›).2
      · exact ⟨MeasurableSet.univ,by simp⟩
    refine ⟨hA.1.inter hA'.1,?_⟩
    change μ (A∩A')ᶜ≤ENNReal.ofReal (1*Real.exp (-a*likelihoodScale N))
    rw [compl_inter,one_mul]
    calc
      _ ≤ μ Aᶜ+μ A'ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale N))+ENNReal.ofReal (Real.exp (-a'*likelihoodScale N)) := by
        simpa only [one_mul] using add_le_add hA.2 hA'.2
      _ ≤ _ := confidence_two ha hp
  · intro te hte Z hZ hpass
    refine ⟨hQ te hte Z hZ ?_,hQ' te hte Z hZ ?_⟩
    · intro s hs hst
      have hh := (hpass s (Finset.mem_union_left _ hs) hst).1
      simpa [H,hs] using hh
    · intro s hs hst
      have hh := (hpass s (Finset.mem_union_right _ hs) hst).2
      simpa [H,hs] using hh

end ChaosF.Proofs
