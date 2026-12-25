module
public import ChaosF.Section5.Proofs.NoncentralTaylor
public import ChaosF.Section5.Proofs.NoncentralScalar

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Taylor on a small pair with independent clipped replacements
of the two first variations. -/
theorem nc_pair_taylor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V×V→ℝ) (hF : ContDiff ℝ 2 F) (ell W R₁ R₂ : ℝ) (hell : 0<ell) (hW : 0≤W)
    (hF₁ : ‖fderiv ℝ F 0‖≤W/ell)
    (hF₂ : ∀ x,‖x‖≤2*ell→‖iteratedFDeriv ℝ 2 F x‖≤W/ell^2)
    (e₁ e₂ c₁ c₂ : V) (he₁ : ‖e₁‖≤ell) (he₂ : ‖e₂‖≤ell)
    (hR₁ : ‖e₁-c₁‖/ell≤R₁) (hR₂ : ‖e₂-c₂‖/ell≤R₂) :
    |F (e₁,e₂)-F 0-fderiv ℝ F 0 (c₁,0)-fderiv ℝ F 0 (0,c₂)|≤
      W*((‖e₁‖/ell)^2+(‖e₂‖/ell)^2+R₁+R₂) := by
  let D := fderiv ℝ F 0
  have hsmall : ‖(e₁,e₂)‖≤2*ell := by rw [Prod.norm_def]; exact (max_le he₁ he₂).trans (by linarith)
  have hTaylor := nc_taylor_local F hF (D:=W/ell^2) (R:=2*ell) (by positivity) (by positivity) hF₂ (e₁,e₂) hsmall
  have hnorm : ‖(e₁,e₂)‖^2≤‖e₁‖^2+‖e₂‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖e₁‖ ‖e₂‖ with hh|hh
    · rw [max_eq_right hh]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hh]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hTaylor' : |F (e₁,e₂)-F 0-D (e₁,e₂)|≤W*((‖e₁‖/ell)^2+(‖e₂‖/ell)^2) :=
    hTaylor.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring))
  have hb₁ : |D (e₁-c₁,0)|≤W*R₁ := by
    have hn : ‖(e₁-c₁,(0:V))‖=‖e₁-c₁‖ := by rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    have hh := (D.le_opNorm (e₁-c₁,0)).trans (mul_le_mul_of_nonneg_right hF₁ (norm_nonneg _))
    rw [Real.norm_eq_abs,hn] at hh
    refine hh.trans ?_
    calc
      _ = W*(‖e₁-c₁‖/ell) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR₁ hW
  have hb₂ : |D (0,e₂-c₂)|≤W*R₂ := by
    have hn : ‖((0:V),e₂-c₂)‖=‖e₂-c₂‖ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    have hh := (D.le_opNorm (0,e₂-c₂)).trans (mul_le_mul_of_nonneg_right hF₁ (norm_nonneg _))
    rw [Real.norm_eq_abs,hn] at hh
    refine hh.trans ?_
    calc
      _ = W*(‖e₂-c₂‖/ell) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR₂ hW
  have he : D (e₁,e₂)-D (c₁,0)-D (0,c₂)=D (e₁-c₁,0)+D (0,e₂-c₂) := by
    rw [←map_add,←map_sub,←map_sub]
    congr 1
    ext <;> simp
  change |F (e₁,e₂)-F 0-D (c₁,0)-D (0,c₂)|≤_
  have heq : F (e₁,e₂)-F 0-D (c₁,0)-D (0,c₂)=
      (F (e₁,e₂)-F 0-D (e₁,e₂))+D (e₁-c₁,0)+D (0,e₂-c₂) := by linarith only [he]
  rw [heq]
  linarith only [abs_add_le (F (e₁,e₂)-F 0-D (e₁,e₂)) (D (e₁-c₁,0)),
    abs_add_le (F (e₁,e₂)-F 0-D (e₁,e₂)+D (e₁-c₁,0)) (D (0,e₂-c₂)),hTaylor',hb₁,hb₂]

end ChaosF.Proofs
