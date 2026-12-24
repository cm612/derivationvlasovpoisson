module
public import ChaosF.Section6.Proofs.ProbeClip
public import ChaosF.Section6.Proofs.GuardScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem probe_den_ge_one {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    1 ≤ F.den s Z i j := le_max_left _ _

theorem probe_den_B_bound {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    gz 1 N*F.beta s Z i j ≤ F.den s Z i j := by
  have hz : 0 < gz 1 N := guard_gz_pos N (lt_of_lt_of_le (by decide : 0 < 2) h.two) _
  have hg := probe_gam_nonneg s Z P Bs T pad Cf cf h i j hR hτ
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hg) hz.le).trans (le_max_right _ _)

theorem probe_clip_size {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖(F.corr s Z i j t).1‖/F.den s Z i j ≤ scRf N/gz 1 N := by
  have hz : 0 < gz 1 N := guard_gz_pos N (lt_of_lt_of_le (by decide : 0 < 2) h.two) _
  have hd : 0 < F.den s Z i j := zero_lt_one.trans_le (probe_den_ge_one s Z i j)
  have hb := probe_beta_nonneg s Z i j h.mem.2 hR hτ
  have hG : gz 1 N*F.gam s Z i j ≤ F.den s Z i j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) hz.le).trans (le_max_right _ _)
  have hc := probe_raw_corr_bound s Z P Bs T pad Cf cf h i j hR hτ t ht
  apply (div_le_div_iff₀ hd hz).mpr
  have hh := mul_le_mul_of_nonneg_left hG hR.le
  nlinarith [mul_le_mul_of_nonneg_right hc hz.le]

theorem probe_clipped_diff {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hD : 0 ≤ D) (hD' : D ≤ 2*scRf N) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D) (i j : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖(F.den s Z i j)⁻¹ • (F.corr s Z i j t).1-(F.den s Z' i j)⁻¹ • (F.corr s Z' i j t).1‖ ≤ 
      D*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) := by
  let B := F.beta s Z' i j
  let K := max 0 (Bs 1)
  let U := D*(2916*K*B+2*Cf*scTau N^2)
  let d := F.den s Z i j
  let e := F.den s Z' i j
  let z := gz 1 N
  let R := scRf N
  have hd : 0 < d := zero_lt_one.trans_le (probe_den_ge_one s Z i j)
  have he : 0 < e := zero_lt_one.trans_le (probe_den_ge_one s Z' i j)
  have he1 : 1 ≤ e := probe_den_ge_one s Z' i j
  have hz : 0 < z := guard_gz_pos N (lt_of_lt_of_le (by decide : 0 < 2) h.two) _
  have hK : 0 ≤ K := le_max_left _ _
  have hB : 0 ≤ B := probe_beta_nonneg s Z' i j h.mem.2 hR hτ
  have hcf := h.env.data.C_pos
  have hU : 0 ≤ U := by unfold U; positivity
  have hBz : z*B ≤ e := probe_den_B_bound s Z' P Bs T pad Cf cf h i j hR hτ
  have hBe : B/e ≤ 1/z := (div_le_div_iff₀ he hz).mpr (by simpa [mul_comm] using hBz)
  have hden : |d-e| ≤ z*(364*D/R*B+2*U/R) := by
    unfold d e Pred.den
    have hb := probe_beta_diff s Z Z' P Bs T pad Cf cf D h hexp hD hD' hZ i j hR hτ
    have hg := probe_gam_diff s Z Z' P Bs T pad Cf cf D h hexp hD hD' hZ i j hR hτ
    have hg' : |F.gam s Z i j-F.gam s Z' i j| ≤ 2*U/R := hg.trans_eq (by unfold U R K B; ring)
    have hh := abs_max_sub_max_le_max (1:ℝ) (z*(F.beta s Z i j+F.gam s Z i j)) 1 (z*(F.beta s Z' i j+F.gam s Z' i j))
    simp only [sub_self,abs_zero] at hh
    rw [max_eq_right (abs_nonneg (z*(F.beta s Z i j+F.gam s Z i j)-z*(F.beta s Z' i j+F.gam s Z' i j)))] at hh
    rw [←mul_sub,abs_mul,abs_of_pos hz] at hh
    change |max 1 (z*(F.beta s Z i j+F.gam s Z i j))-max 1 (z*(F.beta s Z' i j+F.gam s Z' i j))| ≤ _
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hz.le)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hb hg')
  have hc := (probe_corr_diff s Z Z' P Bs T pad Cf cf D h hexp hD hD' hZ i j hR hτ t ht).1
  have hsize := probe_clip_size s Z P Bs T pad Cf cf h i j hR hτ t ht
  have hnorm := probe_ratio_diff (F.corr s Z i j t).1 (F.corr s Z' i j t).1 d e hd he
  refine hnorm.trans ?_
  have hterm : (‖(F.corr s Z i j t).1‖/d)*|d-e| /e ≤ (R/z)*(z*(364*D/R*B+2*U/R))/e := by
    exact div_le_div_of_nonneg_right (mul_le_mul hsize hden (abs_nonneg _) (by unfold R z; positivity)) he.le
  calc
    _  ≤  U/e+(R/z)*(z*(364*D/R*B+2*U/R))/e := add_le_add (div_le_div_of_nonneg_right hc he.le) hterm
    _ = (3*U+364*D*B)/e := by field_simp [hz.ne',(show R≠0 from hR.ne'),he.ne'] <;> ring
    _ = D*((8748*K+364)*(B/e)+6*Cf*scTau N^2/e) := by unfold U; ring
    _  ≤  D*((8748*K+364)*(1/z)+6*Cf*scTau N^2) := by
      gcongr
      exact div_le_self (by positivity) he1
    _ = _ := by unfold z K; ring

end ChaosF.Proofs
