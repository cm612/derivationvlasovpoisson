module
public import ChaosF.Section4.StepDefs
public import RepulsiveChaos.Step.Rest.ColumnDyadic

@[expose] public section
namespace ChaosF.Proofs
open Set Finset
set_option backward.isDefEq.respectTransparency false

theorem packing_row_count {N : ℕ} (X : Fin N → Pos) (S : Finset (Fin N)) (d M : ℝ)
    (hd : 0 < d) (hM : 0 ≤ M)
    (hc : ∀ x : Pos, ((S.filter fun j => ‖X j-x‖ ≤ d).card : ℝ) ≤ M)
    (x : Pos) (R : ℝ) (hR : d ≤ R) :
    ((S.filter fun j => ‖x-X j‖ ≤ R).card : ℝ) ≤ 27*M*(R/d)^3 := by
  classical
  let B := S.filter (fun j => ‖x-X j‖ ≤ R)
  have hcluster (i : Fin N) (hi : i ∈ B) :
      ((B.filter (fun j => ‖X j-X i‖ < 2*(d/2))).card : ℝ) ≤ M := by
    have hsub : B.filter (fun j => ‖X j-X i‖ < 2*(d/2)) ⊆ S.filter (fun j => ‖X j-X i‖ ≤ d) := by
      intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,by linarith⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (hc (X i))
  have hh := RepulsiveChaos.StepRest.ball_packing_multiplicity B X x R (d/2) M
    (hd.le.trans hR) (half_pos hd) hM
    (fun i hi => by rw [norm_sub_rev]; exact (Finset.mem_filter.mp hi).2) hcluster
  have hratio : (R+d/2)/(d/2) ≤ 3*(R/d) := by
    apply (div_le_iff₀ (half_pos hd)).mpr
    have h : (3*(R/d))*(d/2)=3*R/2 := by field_simp
    rw [h]
    linarith
  exact hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (add_nonneg (hd.le.trans hR) (half_pos hd).le) (half_pos hd).le) hratio 3) hM).trans_eq (by ring))

theorem packing_row_proof : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Pos) (S : Finset (Fin N)) (d M : ℝ), 0 < d → 1 ≤ M →
    (∀ x : Pos, ((S.filter fun j => ‖X j - x‖ ≤ d).card : ℝ) ≤ M) → ∀ x : Pos, ∑ j ∈ S, (max d ‖x - X j‖ ^ 3)⁻¹ ≤ C * M * Real.log (2 * N) / d ^ 3 := by
  classical
  refine ⟨900,by norm_num,?_⟩
  intro N hN X S d M hd hM hc x
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  let L := Real.log (2*(N:ℝ))
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hL : 1/2 ≤ L := hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  let J := ⌈2*L⌉₊
  have hJlo : 2*L ≤ (J:ℝ) := Nat.le_ceil _
  have hJhi : (J:ℝ) ≤ 4*L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*L by linarith)
    change (J:ℝ) < 2*L+1 at hh
    linarith
  have hlogN : Real.log (N:ℝ) ≤ L := Real.log_le_log hn0 (by linarith)
  have hJN : (N:ℝ) ≤ (2:ℝ)^J := by
    apply (Real.log_le_log_iff hn0 (by positivity)).mp
    rw [Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ (J:ℝ) by positivity)]
  let D := (N:ℝ)*d
  let q := 1/(D^3)
  let δ := 1/(N:ℝ)
  let ρ := fun i => ‖x-X i‖/D
  have hD : 0 < D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hJδ : 1 ≤ (2:ℝ)^J*δ := by unfold δ; rw [mul_one_div,one_le_div hn0]; exact hJN
  have hcount (R : ℝ) (hR : δ ≤ R) :
      ((S.filter (fun i => ρ i ≤ R)).card : ℝ) ≤ (27*M)*(R/δ)^3 := by
    have hdR : d ≤ R*D := by
      have hh := mul_le_mul_of_nonneg_right hR hD.le
      have he : δ*D=d := by unfold δ D; field_simp
      rwa [he] at hh
    have he : S.filter (fun i => ρ i ≤ R) = S.filter (fun i => ‖x-X i‖ ≤ R*D) := by
      ext i
      simp only [Finset.mem_filter,ρ]
      rw [div_le_iff₀ hD]
    rw [he]
    refine (packing_row_count X S d M hd (by linarith) hc x (R*D) hdR).trans_eq ?_
    unfold δ D
    field_simp
  have hsum := RepulsiveChaos.StepRest.dyadic_inverse_cube_sum S ρ q δ (27*M) hq hδ (by positivity) J hJδ hcount
  have hterm (i : Fin N) : q/(max δ (ρ i))^3 = (max d ‖x-X i‖ ^ 3)⁻¹ := by
    have he : max δ (ρ i) = (max d ‖x-X i‖)/D := by
      rw [← max_div_div_right hD.le]
      unfold δ ρ D
      congr 1
      field_simp
    rw [he]
    unfold q
    have hm : 0 < max d ‖x-X i‖ := hd.trans_le (le_max_left _ _)
    field_simp [hD.ne',hm.ne']
  simp_rw [hterm] at hsum
  have hqδ : q/δ^3 = d⁻¹^3 := by unfold q δ D; field_simp
  have htail : q*S.card ≤ d⁻¹^3 := by
    have hcard : (S.card:ℝ) ≤ N := by exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin N))
    calc
      _ ≤ q*(N:ℝ) := mul_le_mul_of_nonneg_left hcard hq
      _ ≤ q*(N:ℝ)^3 := by gcongr; nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) hn 2]
      _ = _ := by unfold q D; field_simp
  refine hsum.trans ?_
  rw [show 8*(27*M)*(J:ℝ)*q/δ^3=8*(27*M)*(J:ℝ)*(q/δ^3) by ring,hqδ]
  have hmain : 8*(27*M)*(J:ℝ)*d⁻¹^3 ≤ 864*M*L*d⁻¹^3 := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJhi (by positivity : 0 ≤ 8*(27*M))) (by positivity : 0 ≤ d⁻¹^3)
    nlinarith only [hh]
  have htail' : q*S.card ≤ 2*M*L*d⁻¹^3 := by
    refine htail.trans ?_
    apply le_mul_of_one_le_left (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ M-1 by linarith) (show 0 ≤ L-1/2 by linarith)]
  calc
    _ ≤ 864*M*L*d⁻¹^3+2*M*L*d⁻¹^3 := add_le_add hmain htail'
    _ ≤ 900*M*L*d⁻¹^3 := by
      nlinarith [show 0 ≤ M*L*d⁻¹^3 by positivity]
    _ = _ := by unfold L; ring
end ChaosF.Proofs
