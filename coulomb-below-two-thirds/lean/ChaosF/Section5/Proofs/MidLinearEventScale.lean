module
public import ChaosF.Section5.Proofs.MidLinearPhysicalPoint
public import ChaosF.Section5.Proofs.CentralDefectUnionScale
public import ChaosF.Section5.Proofs.CoefScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

theorem mid_linear_union_scale (a C : ℝ) (k : ℕ) (hC : 0≤C) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ b : ℝ,0≤b→b≤C*logScale N^k*likelihoodScale N→
      ((N:ℝ)+1)^⌊b⌋₊*(N:ℝ)^100*(3*Real.exp (-((N:ℝ)^(100315*eta+500*eta))))≤
      Real.exp (-a*likelihoodScale N) := by
  obtain ⟨N₀,hN₀⟩ := central_union_absorb (500*eta) a C k (by norm_num [eta]) hC
  refine ⟨N₀,?_⟩
  intro N hNN hN b hb hb'
  have h := hN₀ N hNN b hb hb'
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hE : 3/2≤Real.exp (likelihoodScale N) := by linarith [Real.add_one_le_exp (likelihoodScale N)]
  rw [neg_one_mul] at h
  change _≤Real.exp (-(a+1)*likelihoodScale N) at h
  calc
    _ = (3/2)*(((N:ℝ)+1)^⌊b⌋₊*(N:ℝ)^100*(2*Real.exp (-((N:ℝ)^(100315*eta+500*eta))))) := by ring
    _ ≤ (3/2)*Real.exp (-(a+1)*likelihoodScale N) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem mid_linear_clip_bounded {N : ℕ} (hN : 2≤N) {ell : ℝ} (hell : ell≤1)
    {g : Phase→Phase×ℝ} (hg : IsClip ell (tStar N) g) (x : Phase) : ‖g x‖≤4 := by
  obtain ⟨hh,_,_,_,hp,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  have hp1 : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hts := (coef_large_scales N hN).1
  have hs : tStar N^2≤1 := (coef_tStar_cap N hN).trans ((div_le_one hp).mpr (hh1.trans hp1))
  exact (hg.bound _).trans (by nlinarith)

end ChaosF.Proofs
