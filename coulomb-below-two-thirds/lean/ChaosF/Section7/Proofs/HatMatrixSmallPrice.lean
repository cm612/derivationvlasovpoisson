module
public import ChaosF.Section7.Proofs.MatrixSmallPrice
public import ChaosF.Section7.Proofs.HatMatrixActualIndex

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Fine pairs have launch speed at least Bf/8, so their price
is bounded by 8q/(ε Bf), even below the boundary cutoff Rdir. -/
theorem hat_matrix_fine_price_cap {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ z Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hN : 3≤N) (hpad : scTau N≤pad/2) (hsm : 32*Cf*scTau N≤scBf N) (hlog : 10≤Real.log N)
    (i j : Fin N) (hi : ‖(Z i).2‖≤logScale N^2) (hj : ‖(Z j).2‖≤logScale N^2)
    (hf : Fine F L back Z Y κ z (Icc L.I.b L.T') i j) :
    L.I.pb F.E back (Z i) (Z j)≤8*charge N/(F.E.ε N*scBf N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  obtain ⟨hs,hs',hsp⟩ := stg_pair_speed F L back Z P Bs T pad Cf cf κ z hF hpad hsm hlog _ _ i j hi hj hf hN
  obtain ⟨e,he₁,he₂⟩ := matrix_speed_bin hN _ hs hs'
  have hu : scBf N/4≤scBf N/4*2^(e:ℕ) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hv := (hsp _ hu he₁ he₂).1
  have hpu : scBf N/8≤L.I.pu F.E back (Z i) (Z j) := (show scBf N/8≤_ from by linarith).trans
    ((show ‖(Z i).2-(Z j).2‖≤L.I.pu F.E back (Z i) (Z j) from le_max_left _ _))
  have hpr := prc_cell_pr_ge_eps L.I F.E back (Z i) (Z j) hL.order
  have hpr₀ := he.trans_le hpr
  have hpu₀ : 0<L.I.pu F.E back (Z i) (Z j) := (by positivity : 0<scBf N/8).trans_le hpu
  unfold Step.pb
  have hprod := mul_le_mul hpr hpu (by positivity : 0≤scBf N/8) hpr₀.le
  calc
    _≤charge N/(F.E.ε N*(scBf N/8)) :=
      div_le_div_of_nonneg_left hq (by positivity) hprod
    _=_ := by ring

theorem hat_matrix_small_direct_sum {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ z Λ A K : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hN : 3≤N) (hpad : scTau N≤pad/2) (hsm : 32*Cf*scTau N≤scBf N) (hlog : 10≤Real.log N)
    (S₀ S : Finset (Fin N)) (hspeed : ∀ i∈S,‖(Z i).2‖≤logScale N^2)
    (hK : 0≤K)
    (hT₀ : ∀ i j,0≤Tw F L back Z (Icc F.α F.θ) i j)
    (hT : ∀ i∈S,∑ k∈S.erase i,Tw F L back Z (Icc F.α F.θ) i k≤K)
    (hW : ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E back (Z i) (Z j)≤scRdir N then
      Ww F L back Z Y κ z (Icc L.I.b L.T') i j else 0)≤A) :
    ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E back (Z i) (Z j)≤scRdir N then
      Ww F L back Z Y κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j *
        ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k else 0)≤
      (8*charge N/(F.E.ε N*scBf N))*K*A := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  let C := 8*charge N/(F.E.ε N*scBf N)
  have hC : 0≤C := by unfold C; positivity
  let W := fun i j=>Ww F L back Z Y κ z (Icc L.I.b L.T') i j
  let WT := fun i j=>if L.I.pr F.E back (Z i) (Z j)≤scRdir N then W i j else 0
  have hWT (i j : Fin N) : 0≤WT i j := by unfold WT W Ww; split_ifs <;> positivity
  have hpoint (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S.erase i) :
      (if L.I.pr F.E back (Z i) (Z j)≤scRdir N then
        W i j * bn F L back Z S₀ i j * ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k else 0)≤
        (C*K)*WT i j := by
    by_cases h : L.I.pr F.E back (Z i) (Z j)≤scRdir N
    swap
    · simp [WT,h]
    rw [ite_eq_left h]
    unfold WT
    rw [ite_eq_left h]
    by_cases hf : Fine F L back Z Y κ z (Icc L.I.b L.T') i j
    swap
    · simp [W,Ww,hf]
    have hW₀ : 0≤W i j := by unfold W Ww; split_ifs <;> positivity
    have hbnd : bn F L back Z S₀ i j≤C := by
      unfold bn
      split_ifs
      · exact hat_matrix_fine_price_cap F L back Z Y P Bs T pad Cf cf κ z Λ hF hL hN hpad hsm hlog i j
          (hspeed i hi) (hspeed j (Finset.mem_of_mem_erase hj)) hf
      · exact hC
    have hrow : ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k≤K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun k _ _=>hT₀ _ _)).trans (hT i hi)
    have hprod := mul_le_mul hbnd hrow (Finset.sum_nonneg fun k _=>hT₀ _ _) hC
    exact (show W i j * bn F L back Z S₀ i j * ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k≤W i j*(C*K) from by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hW₀).trans_eq (mul_comm _ _)
  change (∑ i∈S,∑ j∈S.erase i,_)≤(C*K)*A
  calc
    _≤∑ i∈S,∑ j∈S.erase i,(C*K)*WT i j := Finset.sum_le_sum fun i hi=>Finset.sum_le_sum (hpoint i hi)
    _=(C*K)*(∑ i∈S,∑ j∈S.erase i,WT i j) := by simp_rw [←Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left hW (mul_nonneg hC hK)

end ChaosF.Proofs
