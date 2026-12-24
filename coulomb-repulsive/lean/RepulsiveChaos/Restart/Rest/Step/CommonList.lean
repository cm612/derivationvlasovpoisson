module
public import RepulsiveChaos.Step.Rest.RemoveComponents
public import RepulsiveChaos.Step.Rest.Monotonicity

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- The deletion constants are chosen only after the step and shell
constants. Remove entire components meeting the complement of any
shell list, so every endpoint test can use the same restriction. -/
theorem common_shell_list (Cstep Cvar Cm : ℝ) (Kstep Kvar : ℕ)
    (hCstep : 0<Cstep) (hCvar : 0<Cvar) (hCm : 0≤Cm) :
    ∃ Cdel : ℝ,0<Cdel ∧ ∃ Kdel : ℕ,
    ∀ N : ℕ,2≤N → ∀ s : PhysicalStep N,∀ Sstep : Finset (Fin N),
      GeometricStepOutput s Sstep Cstep Kstep →
      ∀ {ι : Type} [Fintype ι], ((Fintype.card ι:ℕ):ℝ)≤Cm*logScale N →
      ∀ lists : ι→Finset (Fin N),
        (∀ k,((N-(lists k).card:ℕ):ℝ)≤Cvar*logScale N^Kvar*likelihoodScale s.δ N) →
      ∃ S : Finset (Fin N), S⊆Sstep ∧ (∀ k,S⊆lists k) ∧
        ((N-S.card:ℕ):ℝ)≤Cdel*logScale N^Kdel*likelihoodScale s.δ N ∧
        (∀ k,(((lists k).card-S.card:ℕ):ℝ)≤Cdel*logScale N^Kdel*likelihoodScale s.δ N) ∧
        GeometricStepOutput s S (max Cstep Cdel) (max Kstep Kdel) := by
  let Cdel := Cstep+Cstep*Cm*Cvar+1
  let Kdel := max Kstep (Kvar+2)
  have hCdel : 0<Cdel := by unfold Cdel;positivity
  refine ⟨Cdel,hCdel,Kdel,?_⟩
  intro N hN s Sstep hStep ι _ hi lists hList
  let L := logScale N
  let p := likelihoodScale s.δ N
  have hL : 1≤L := outer_logScale_one_le hN
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  let R := Finset.univ.biUnion (fun k : ι=>Finset.univ\lists k)
  have hR : (R.card:ℝ)≤Cm*Cvar*L^(Kvar+1)*p := by
    have hc (k : ι) : ((Finset.univ\lists k).card:ℝ)≤Cvar*L^Kvar*p := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      exact hList k
    calc
      _ ≤ ∑ k : ι,((Finset.univ\lists k).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _k : ι,Cvar*L^Kvar*p := Finset.sum_le_sum fun k _=>hc k
      _ = (Fintype.card ι:ℝ)*(Cvar*L^Kvar*p) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hi (show 0≤Cvar*L^Kvar*p by positivity)).trans_eq (by rw [pow_succ];ring)
  obtain ⟨S,hS,hDis,hWhole,hLoss⟩ := StepRest.remove_components s Sstep R Cstep Kstep hCstep.le hStep.2.2.1
  have hcont (k : ι) : S⊆lists k := by
    intro i hi
    by_contra! hn
    exact (Finset.disjoint_left.mp hDis) hi (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩⟩)
  have hLoss' : ((N-S.card:ℕ):ℝ)≤((N-Sstep.card:ℕ):ℝ)+((Sstep.card-S.card:ℕ):ℝ) := by
    have h1 : S.card≤Sstep.card := Finset.card_le_card hS
    have h2 : Sstep.card≤N := by simpa using Sstep.card_le_univ
    exact_mod_cast (show N-S.card≤(N-Sstep.card)+(Sstep.card-S.card) by omega)
  have hPow1 : L^Kstep≤L^Kdel := pow_le_pow_right₀ hL (le_max_left _ _)
  have hPow2 : L^(Kvar+2)≤L^Kdel := pow_le_pow_right₀ hL (le_max_right _ _)
  have hLoss'' : ((N-S.card:ℕ):ℝ)≤Cdel*L^Kdel*p := by
    have hR' := mul_le_mul_of_nonneg_left hR (show 0≤Cstep*L by positivity)
    have he : Cstep*L*(Cm*Cvar*L^(Kvar+1)*p)=Cstep*Cm*Cvar*L^(Kvar+2)*p := by rw [pow_succ,pow_succ];ring
    rw [he] at hR'
    change ((Sstep.card-S.card:ℕ):ℝ)≤Cstep*L*R.card at hLoss
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow1 hCstep.le) hp
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow2 (show 0≤Cstep*Cm*Cvar by positivity)) hp
    have hStepCard := hStep.2.1
    change ((N-Sstep.card:ℕ):ℝ)≤Cstep*L^Kstep*p at hStepCard
    unfold Cdel
    nlinarith only [hLoss',hLoss,hR',hStepCard,h1,h2,show 0≤L^Kdel*p by positivity]
  refine ⟨S,hS,hcont,hLoss'',?_,StepRest.geometric_output_restrict hN s Sstep S Cstep Cdel Kstep Kdel hCstep.le hStep hS hWhole hLoss''⟩
  intro k
  have hh : (((lists k).card-S.card:ℕ):ℝ)≤((N-S.card:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right (by simpa using (lists k).card_le_univ : (lists k).card≤N) S.card
  exact hh.trans hLoss''

end RepulsiveChaos.RestartRest
