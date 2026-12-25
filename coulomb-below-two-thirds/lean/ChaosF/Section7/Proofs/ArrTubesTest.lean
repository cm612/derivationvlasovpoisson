module

public import ChaosF.Section7.Proofs.ArrSparseBound
public import ChaosF.Section7.Proofs.ArrTubeOrdinary

/-! # Tube tests on the retained array -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

private theorem arr_tubes_constants {A K M C l : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ha : A ≤ M) (hk : K ≤ M) (hl : 1 ≤ l) (hC : 30*(1+M)^2*l^2 ≤ C) :
    1 ≤ C ∧ 3*K*(2*A+8*l^2*A) ≤ C := by
  have hm := hA.trans ha
  have hl' : 1 ≤ l^2 := one_le_pow₀ hl
  constructor
  · refine le_trans ?_ hC
    have he : 1 ≤ (1+M)^2 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) he) hl'
  · calc
      _ ≤ 3*M*(2*l^2*M+8*l^2*M) := by
        have he : 2*A ≤ 2*l^2*M := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ha.trans (le_mul_of_one_le_left hm hl')) (by norm_num)
        gcongr
      _ = 30*M^2*l^2 := by ring
      _ ≤ 30*(1+M)^2*l^2 := by gcongr; linarith
      _ ≤ C := hC

theorem arr_tubes_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S => Tubes F L b Z (ypos F L b Z) κ Λ S := by
  obtain ⟨n,hvel⟩ := arr_sparse_speed P Bs T pad Cf cf
  obtain ⟨n',hbox⟩ := pth_log_small 2 2 3 (by norm_num)
  have hd := arr_tube_data P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  have he := arr_sparse_event P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  refine arr_raise (arr_collect (a:=a) hd he) 30 2 2 (n+n') (by norm_num) ?_
  intro N hN F L b Z Λ M C c S₀ S h ho _ hM hMC hpoly hdata
  obtain ⟨_,hok⟩ := ho
  obtain ⟨⟨A,hA,_,_,hA'⟩,K,hK,_,_,hK'⟩ := hdata
  have hn := h.two
  have hl := st_logScale_one hn
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hAC := hA.2.trans hMC
  obtain ⟨hC,hL⟩ := arr_tubes_constants hA.1.le hK.1.le hA.2 hK.2 hl hpoly
  obtain ⟨hc,hw⟩ := arr_tube_ordinary hn F L b Z S κ A C h.env.beta hA.1.le hAC hC hA'
  obtain ⟨S',hs,hco⟩ := hA'.coarse
  obtain ⟨hr,hcol⟩ := arr_tube_rows_of_coarse hn F L b Z A S S' hs hco
  refine ⟨hc,hw,fun i hi => (hr i hi).trans hAC,fun k => (hcol k).trans hAC,?_⟩
  intro z hz x y u hy hyt hu hsp
  have hmesh : lightMesh N ≤ L.I.h := by
    rcases hok.level with he | he
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hh := (light_mesh_pos N hn).le.trans hmesh
  have hh₁ : L.I.h ≤ 1 := by
    rcases hok.level with he | he
    · rw [he.1]; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
    · rw [he.1]; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hbox' : logScale N^3+logScale N^2 ≤ (N:ℝ)^2 := by
    have hb := hbox N (by omega)
    rw [Real.rpow_two] at hb
    have hh' := (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hn₁))).mp hb
    have hl' : logScale N^2 ≤ logScale N^3 := pow_le_pow_right₀ hl (by omega)
    linarith only [hh',hl',sq_nonneg (N:ℝ)]
  have hT := arr_sparse_bound hn F L b Z S κ A K hA.1.le hK.1.le h.ok.length hh hh₁ hmesh hbox'
    (hvel F N _ (by omega) h Z) hA' hK' z hz x y u hy hyt hu hsp
  refine hT.trans ?_
  change _ ≤ C*arr_sparse_cost L z y u
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hL
    (arr_sparse_cost_nonneg L hh z y u))

end ChaosF.Proofs
