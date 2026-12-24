module
public import ChaosF.Section4.Proofs.TestedProb

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem tested_of_family_proof (a : ℝ) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ (E : Env) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ k → ∀ (s : ι → ℝ) (G : ι → Set (Config N)),
    (∀ j, s j ∈ Icc 0 E.T ∧ SampleGood (a + 1) 1 (productLaw E.f (s j) N) (G j)) → ∀ Q : (ℝ → Config N) → ℝ → Prop,
      (∀ te ∈ obsMesh E.T N, ∀ Z : ℝ → Config N, E.Solution Z → (∀ j, s j ≤ te → Z (s j) ∈ G j) → Q Z te) → Tested E a k Q := by
  classical
  obtain ⟨N₀,hpoly⟩ := polynomial_paid_by_confidence k 1 (by norm_num)
  refine ⟨N₀,?_⟩
  intro E N hN₀ hN ι _ hcard s G hG Q hQ
  let T : Finset ℝ := Finset.univ.image s
  let fibre := fun t => Finset.univ.filter (fun j => s j=t)
  let H := fun t => ⋂ j∈fibre t, G j
  refine ⟨T,H,?_,?_,?_⟩
  · have hc : T.card≤Fintype.card ι := Finset.card_image_le.trans_eq (Finset.card_univ)
    exact (by exact_mod_cast hc : (T.card:ℝ)≤Fintype.card ι).trans hcard
  · intro t ht
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
    have htI : t∈Icc 0 E.T := he ▸ (hG j).1
    refine ⟨htI,?_⟩
    have hm : ∀ i∈fibre t, MeasurableSet (G i) := fun i hi => (hG i).2.1
    have hmeas : MeasurableSet (H t) := by
      dsimp [H]
      exact MeasurableSet.biInter (Finset.countable_toSet _) hm
    refine ⟨hmeas,?_⟩
    let μ := productLaw E.f t N
    let p := likelihoodScale N
    have hbad (i : ι) (hi : i∈fibre t) : μ (G i)ᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
      have he : s i=t := (Finset.mem_filter.mp hi).2
      have hh := (hG i).2.2
      rw [he] at hh
      simpa only [one_mul] using hh
    have hcard' : ((fibre t).card : ℝ)≤(N:ℝ)^k := by
      have h : (fibre t).card≤Fintype.card ι := (Finset.card_filter_le _ _).trans_eq Finset.card_univ
      exact (by exact_mod_cast h : ((fibre t).card : ℝ)≤Fintype.card ι).trans hcard
    have heq : (H t)ᶜ=⋃ i∈fibre t, (G i)ᶜ := by ext z; simp [H]
    change μ (H t)ᶜ ≤ ENNReal.ofReal (1*Real.exp (-a*p))
    rw [heq,one_mul]
    calc
      _ ≤ ∑ i∈fibre t, μ (G i)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i∈fibre t, ENNReal.ofReal (Real.exp (-(a+1)*p)) := Finset.sum_le_sum hbad
      _ = ENNReal.ofReal (((fibre t).card:ℝ)*Real.exp (-(a+1)*p)) := by
        rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp p*Real.exp (-(a+1)*p)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (hcard'.trans (by simpa only [one_mul] using hpoly N hN₀)) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 2; ring
  · intro te hte Z hZ hpass
    apply hQ te hte Z hZ
    intro j hj
    have hs : s j∈T := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have hh := hpass (s j) hs hj
    have hmem : j∈fibre (s j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    exact mem_iInter.mp (mem_iInter.mp hh j) hmem

end ChaosF.Proofs
