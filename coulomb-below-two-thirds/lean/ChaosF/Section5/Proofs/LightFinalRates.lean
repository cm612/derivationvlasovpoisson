module
public import ChaosF.Section5.Proofs.LightActualRow

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S5
open scoped ENNReal

theorem light_four_events {N : ℕ} {μ : Measure (Config N)} (a : ℝ) (hN : 2≤N)
    {G₁ G₂ G₃ G₄ : Set (Config N)}
    (h₁ : SampleGood (a+4) 1 μ G₁) (h₂ : SampleGood (a+4) 1 μ G₂)
    (h₃ : SampleGood (a+4) 1 μ G₃) (h₄ : SampleGood (a+4) 1 μ G₄) :
    SampleGood a 1 μ ((G₁∩G₂)∩(G₃∩G₄)) := by
  have he : a+2+2=a+4 := by ring
  have he' : a+1+2=a+2+1 := by ring
  have h12 := future_good_inter (a:=a+2) hN (he.symm ▸ h₁) (he.symm ▸ h₂)
  have h34 := future_good_inter (a:=a+2) hN (he.symm ▸ h₃) (he.symm ▸ h₄)
  have h := future_good_inter (a:=a+1) hN (he'.symm ▸ h12) (he'.symm ▸ h34)
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [one_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [(future_step_scales N hN).2.2.2.2.1]))

/-- Mean-field correction after multiplication by N and by the
receiving norm, at the central threshold. -/
theorem light_mean_scale {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (N : ℕ) (hN : 2≤N) (C c : ℝ) (hC : 0≤C) (hc : 0≤c)
    (hsmall : charge N/scH N≤tStar N) :
    (N:ℝ)*c*(C*charge N*scH N*((E.ε N)^2+charge N))≤2*c*C*tStar N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hq : 0<charge N := by unfold charge; positivity
  obtain ⟨hh,_,_,_,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  have he : (E.ε N)^2≤charge N := by
    unfold Env.ε coreRadius charge
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith [hE.beta.1])
  have hhq : scH N*charge N≤tStar N := by
    calc
      _ ≤ charge N := mul_le_of_le_one_left hq.le hh1
      _ ≤ charge N/scH N := le_div_self hq.le hh hh1
      _ ≤ _ := hsmall
  have hNq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  calc
    _ = c*C*(scH N*((E.ε N)^2+charge N)) := by
      calc _ = ((N:ℝ)*charge N)*(c*C*(scH N*((E.ε N)^2+charge N))) := by ring
           _ = _ := by rw [hNq,one_mul]
    _ ≤ c*C*(scH N*(2*charge N)) := by gcongr; linarith
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hhq (show 0≤2*c*C by positivity)]

end ChaosF.Proofs
