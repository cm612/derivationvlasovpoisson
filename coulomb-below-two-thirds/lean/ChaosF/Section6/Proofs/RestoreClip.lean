module

public import ChaosF.Section6.Proofs.ProbeClippedStability

@[expose] public section
namespace ChaosF.S6

open Set ChaosF.Proofs
set_option backward.isDefEq.respectTransparency false

theorem restore_gamma_of_corr {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf D : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hc : ∀ t ∈ Icc s F.θ, ‖(F.corr s Z i j t).1-(F.corr s Z' i j t).1‖ ≤ D ∧
      scTau N*‖(F.corr s Z i j t).2-(F.corr s Z' i j t).2‖ ≤ D) :
    |F.gam s Z i j - F.gam s Z' i j| ≤ 2*D/scRf N := by
  let f := fun t => ‖(F.corr s Z i j t).1‖+scTau N*‖(F.corr s Z i j t).2‖
  let g := fun t => ‖(F.corr s Z' i j t).1‖+scTau N*‖(F.corr s Z' i j t).2‖
  have hfg (t : ℝ) (ht : t ∈ Icc s F.θ) : |f t-g t| ≤ 2*D := by
    have h1 := abs_norm_sub_norm_le (F.corr s Z i j t).1 (F.corr s Z' i j t).1
    have h2 := abs_norm_sub_norm_le (F.corr s Z i j t).2 (F.corr s Z' i j t).2
    have heq : f t - g t =
        (‖(F.corr s Z i j t).1‖-‖(F.corr s Z' i j t).1‖) +
          scTau N*(‖(F.corr s Z i j t).2‖-‖(F.corr s Z' i j t).2‖) := by unfold f g; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hτ.le]
    exact (add_le_add (h1.trans (hc t ht).1)
      ((mul_le_mul_of_nonneg_left h2 hτ.le).trans (hc t ht).2)).trans_eq (by ring)
  have hh := probe_sup_diff (Icc s F.θ) ⟨s,le_rfl,h.mem.2⟩ f g (2*D)
    (probe_corr_sup s Z P Bs T pad Cf cf h i j) (probe_corr_sup s Z' P Bs T pad Cf cf h i j) hfg
  change |(scRf N)⁻¹*sSup (f '' Icc s F.θ)-(scRf N)⁻¹*sSup (g '' Icc s F.θ)| ≤ _
  rw [←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR.le)).trans_eq (by ring)

/-- The factor in the denominator difference is cancelled by the
size of the already clipped correction. -/
theorem restore_clipped_of_corr {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf D B : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : |F.beta s Z i j-F.beta s Z' i j| ≤ B)
    (hc : ∀ t ∈ Icc s F.θ, ‖(F.corr s Z i j t).1-(F.corr s Z' i j t).1‖ ≤ D ∧
      scTau N*‖(F.corr s Z i j t).2-(F.corr s Z' i j t).2‖ ≤ D)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖(F.den s Z i j)⁻¹ • (F.corr s Z i j t).1-(F.den s Z' i j)⁻¹ • (F.corr s Z' i j t).1‖ ≤
      3*D + scRf N*B := by
  let d := F.den s Z i j
  let e := F.den s Z' i j
  let R := scRf N
  let z := gz 1 N
  let X := (F.corr s Z i j t).1
  let Y := (F.corr s Z' i j t).1
  have hd : 0 < d := zero_lt_one.trans_le (probe_den_ge_one s Z i j)
  have he₁ : 1 ≤ e := probe_den_ge_one s Z' i j
  have he : 0 < e := zero_lt_one.trans_le he₁
  have hz : 0 < z := guard_gz_pos N (lt_of_lt_of_le (by decide : 0 < 2) h.two) _
  have hG := restore_gamma_of_corr s Z Z' P Bs T pad Cf cf D h i j hR hτ hc
  have hden : |d-e| ≤ z*(B+2*D/R) := by
    have hh := abs_max_sub_max_le_max (1:ℝ) (z*(F.beta s Z i j+F.gam s Z i j)) 1
      (z*(F.beta s Z' i j+F.gam s Z' i j))
    simp only [sub_self,abs_zero] at hh
    rw [max_eq_right (abs_nonneg (z*(F.beta s Z i j+F.gam s Z i j)-z*(F.beta s Z' i j+F.gam s Z' i j)))] at hh
    rw [←mul_sub,abs_mul,abs_of_pos hz,add_sub_add_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb hG)) hz.le)
  have hsize : ‖X‖/d ≤ R/z := probe_clip_size s Z P Bs T pad Cf cf h i j hR hτ t ht
  have hnonneg : 0 ≤ R/z := div_nonneg hR.le hz.le
  change ‖d⁻¹ • X-e⁻¹ • Y‖ ≤ _
  calc
    _ ≤ ‖X-Y‖/e+(‖X‖/d)*|d-e|/e := probe_ratio_diff X Y d e hd he
    _ ≤ D/e+((R/z)*(z*(B+2*D/R)))/e :=
      add_le_add (div_le_div_of_nonneg_right (hc t ht).1 he.le)
        (div_le_div_of_nonneg_right (mul_le_mul hsize hden (abs_nonneg _) hnonneg) he.le)
    _ = (3*D+R*B)/e := by field_simp [hz.ne',show R ≠ 0 from hR.ne',he.ne'] <;> ring
    _ ≤ _ := div_le_self (by positivity) he₁

end ChaosF.S6
