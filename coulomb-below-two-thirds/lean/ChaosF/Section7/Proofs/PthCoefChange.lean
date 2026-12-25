module

public import ChaosF.Section7.Proofs.PthCoefDev
public import ChaosF.Section7.Proofs.PthCoefGain
public import ChaosF.Section7.Proofs.PthCoefSum
public import ChaosF.Section7.Proofs.PthCoefSupport

/-! # Change of coefficient, L8330–8352 -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem pth_coef_change (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) :
    AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ _ _ _ c _ S => ∀ back, ∀ z ∈ Icc (F.E.ε N) (scRho N),
    ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back (Z (L.I.from' back)) (yv F L Z U back) κ z (Icc L.I.b L.T') i j / min 1 (spd F L back (Z (L.I.from' back)) i j) * (dvv F L Z i + dvv F L Z j) ≤ tiny L c := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨K₀,c₂,hc₂,?_⟩
  intro K hK c' hc'
  obtain ⟨κ₀,Ct₀,mt₀,hk⟩ := hstep K hK c' hc'
  refine ⟨max κ₀ 0,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := hk κ ((le_max_left _ _).trans hκ) Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨Nr,hr⟩ := pth_coef_radius κ
  obtain ⟨Ng,hg⟩ := pth_coef_gain C₁ Cl m₂ ml
  refine ⟨1,1/100,one_pos,by norm_num,0,max 2 (max Nq (max Nr Ng)),?_⟩
  intro F N L Z U S₀ S hN hsetup hdata back z hz
  have hN₂ : 2 ≤ N := by omega
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hh : scH N ≤ L.I.h := by
    rcases hdata.ok.level with ho|hi
    · rw [ho.1]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    · exact hi.1.ge
  have hh' : 0 < L.I.h := (show 0 < scH N from Real.rpow_pos_of_pos hp _).trans_le hh
  have htarget : 0 ≤ tiny L (1/100) := by unfold tiny likelihoodScale; positivity
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    exact htarget
  let s := L.I.from' back
  let A := fun i j => ∃ t ∈ Icc F.α F.θ, ‖(F.rel s (Z s) i j t).1‖ ≤ 20 * scRf N
  let f := fun i j => Uw F L back (Z s) (yv F L Z U back) κ z (Icc L.I.b L.T') i j /
    min 1 (spd F L back (Z s) i j)
  have htest := hdata.tests back
  have hD : 0 ≤ C₁ * logScale N ^ m₂ := by
    obtain ⟨i,hi⟩ := hS
    exact (Nat.cast_nonneg _).trans (htest.visits.degree i hi)
  have hsymm (i j : Fin N) : A i j ↔ A j i := by
    constructor <;> rintro ⟨t,ht,h⟩ <;> refine ⟨t,ht,?_⟩ <;>
      simp only [Pred.rel, Prod.fst_sub, norm_sub_rev (F.path s (Z s) i t).1] at h ⊢ <;> exact h
  have hsupp : ∀ i ∈ S, ∀ j ∈ S.erase i, f i j ≠ 0 → A i j := by
    intro i hi j hj hf
    have hji := Finset.mem_erase.mp hj
    refine pth_coef_support (Z := Z) (U := U) hN₂ hP back (hsetup back)
      hdata.ok.order hdata.ok.start hdata.ok.stop ((le_max_right _ _).trans hκ)
      (hr N (by omega) hN₂) hz.2 i j ?_ ?_
    · intro hm t ht
      obtain ⟨_,_,_,hq⟩ := hQ F N L Z U S₀ S (by omega) hsetup hdata i hi j hji.2 hji.1.symm hm
      have hρ : scRho N ≤ scRf N :=
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
      exact (hq t ht).2.1.trans ((mul_le_of_le_one_left (Real.rpow_nonneg hp.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hcq.le))).trans hρ)
    · by_contra h
      exact hf (by simp [f,s,Uw,h])
  have hd := pth_coef_dev F L Z hdata.ok.order htest.sub hdata.list
  have hsq := pth_coef_sum S A hsymm hD htest.visits.degree (dvv F L Z) f hsupp hd
    (htest.visits.square z hz)
  exact le_of_sq_le_sq (hsq.trans (hg N (by omega) hN₂ L.I.h hh)) htarget

end ChaosF.Proofs
