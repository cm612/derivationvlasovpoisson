module

public import ChaosF.Section7.Proofs.OutFarMesh

/-! # Combining finite tests and their exceptional labels -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

theorem arr_grid_combine (a : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (ι : Type) (K : Finset ι), (K.card:ℝ) ≤ (N:ℝ)^m →
      ∀ (μ : Measure (Config N)) (B : ℝ) (Q : ι → Config N → Finset (Fin N) → Prop),
      (∀ i ∈ K, ∃ G : Set (Config N), SampleGood (a+1) 1 μ G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ B ∧ Q i Z O) →
      ∃ G : Set (Config N), SampleGood a 1 μ G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ K.card*B ∧
          ∀ i ∈ K, ∃ D ⊆ O, Q i Z D := by
  obtain ⟨N₀,hpay⟩ := polynomial_paid_by_confidence m 1 one_pos
  refine ⟨N₀,?_⟩
  intro N hN ι K hK μ B Q h
  choose G hG hgood using (fun i : ↥K => h i i.property)
  let H := ⋂ i ∈ K.attach, G i
  refine ⟨H,⟨Finset.measurableSet_biInter _ (fun i _ => (hG i).1),?_⟩,?_⟩
  · dsimp only [H]
    rw [Set.compl_iInter₂,one_mul]
    calc
      _ ≤ ∑ i ∈ K.attach, μ (G i)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ K.attach, ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
        Finset.sum_le_sum fun i _ => by simpa only [one_mul] using (hG i).2
      _ = ENNReal.ofReal ((K.card:ℝ)*Real.exp (-(a+1)*likelihoodScale N)) := by
        rw [Finset.sum_const,Finset.card_attach,nsmul_eq_mul,← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hK.trans (by simpa only [one_mul] using hpay N hN)) (Real.exp_pos _).le)
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  intro Z hZ
  choose O hO hQ using fun i : ↥K => hgood i Z (Set.mem_iInter₂.mp hZ i (Finset.mem_attach _ _))
  refine ⟨K.attach.biUnion O,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ K.attach, ((O i).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ K.attach, B := Finset.sum_le_sum fun i _ => hO i
      _ = _ := by simp [nsmul_eq_mul]
  intro i hi
  exact ⟨O ⟨i,hi⟩,fun _ hj => Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_attach _ _,hj⟩,hQ ⟨i,hi⟩⟩

end ChaosF.Proofs
