module
public import ChaosF.Section6.Proofs.ProbeClippedStability

@[expose] public section
namespace ChaosF.Proofs
open Set
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem probe_scales (Cf κ : ℝ) (hκ : 0 < κ) (Bs : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → Real.exp (max 1 Cf*scTau N) ≤ 2 ∧
      4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4 ∧
      κ*scRho N ≤ scRf N ∧ 2*Cf*scTau N ≤ scBf N/4 := by
  let K := 8748*max 0 (Bs 1)+364
  have hK : 0 < K := by unfold K; positivity
  have hC : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₁,hN₁⟩ := nc_small_scales Cf
  obtain ⟨N₂,hN₂⟩ := cap_small_power (100194*eta) (1/100) (by unfold eta; norm_num) (by norm_num)
  obtain ⟨N₃,hN₃⟩ := cap_small_power (200388*eta) (1/(1000*max 1 Cf)) (by unfold eta; norm_num) (by positivity)
  obtain ⟨N₄,hN₄⟩ := cap_small_power (eta/50) (1/(100*K)) (by unfold eta; norm_num) (by positivity)
  obtain ⟨N₅,hN₅⟩ := cap_small_power (63832*eta) (1/κ) (by unfold eta; norm_num) (by positivity)
  obtain ⟨N₆,hN₆⟩ := cap_small_power (10194*eta) (1/(8*max 1 Cf)) (by unfold eta; norm_num) (by positivity)
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆)))),?_⟩
  intro N hN hN2
  have hn : 0 < N := by omega
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hz := guard_gz_pos N hn 1
  have h2 : scTau N ≤ 1/100 := by
    have hh := hN₂ N (by omega)
    unfold scTau powScale; push_cast; simpa only [neg_mul] using hh
  have h3 : scTau N^2 ≤ 1/(1000*max 1 Cf) := by
    have hh := hN₃ N (by omega)
    unfold scTau powScale
    rw [←Real.rpow_mul_natCast hn0.le]
    convert hh using 1; congr 1; push_cast; ring
  have h4 : K/gz 1 N ≤ 1/100 := by
    have hh := hN₄ N (by omega)
    have he : (gz 1 N)⁻¹=(N:ℝ)^(-(eta/50)) := by unfold gz; rw [one_mul,Real.rpow_neg hn0.le]
    rw [←he] at hh
    calc
      _ = K*(gz 1 N)⁻¹ := by ring
      _  ≤  K*(1/(100*K)) := mul_le_mul_of_nonneg_left hh hK.le
      _ = _ := by field_simp
  have h3' : Cf*scTau N^2 ≤ 1/1000 := by
    calc
      _  ≤  max 1 Cf*scTau N^2 := by gcongr; exact le_max_right _ _
      _  ≤  max 1 Cf*(1/(1000*max 1 Cf)) := mul_le_mul_of_nonneg_left h3 hC.le
      _ = _ := by field_simp [hC.ne']
  have h5 : scRho N/scRf N=(N:ℝ)^(-(63832*eta)) := by
    unfold scRho scRf powScale; rw [←Real.rpow_sub hn0]; congr 1; push_cast; ring
  have h5' := (div_le_iff₀ hR).mp (h5 ▸ hN₅ N (by omega))
  have h6 : scTau N/scBf N=(N:ℝ)^(-(10194*eta)) := by
    unfold scTau scBf powScale; rw [←Real.rpow_sub hn0]; congr 1; push_cast; ring
  have h6' := (div_le_iff₀ hb).mp (h6 ▸ hN₆ N (by omega))
  refine ⟨(hN₁ N (by omega)).1,?_,?_,?_⟩
  · change 4*scTau N + 2*(K/gz 1 N+6*Cf*scTau N^2) ≤ _
    linarith
  · have hh := mul_le_mul_of_nonneg_left h5' hκ.le
    field_simp [hκ.ne'] at hh
    exact hh
  · calc
      _  ≤  2*max 1 Cf*scTau N := by gcongr; exact le_max_right _ _
      _  ≤  2*max 1 Cf*(1/(8*max 1 Cf)*scBf N) := by gcongr
      _ = _ := by field_simp [hC.ne']; ring

theorem probe_relative_near_identity {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (hD : 0 ≤ D) (hD' : D ≤ 2*scRf N) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D) (i j : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖((F.dz s Z i j t).1-(F.dz s Z' i j t).1)-(((Z i).1-(Z j).1)-((Z' i).1-(Z' j).1))‖ ≤ D/4 := by
  let K := (8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2
  let a := fun l => ((F.path s Z l t).1-(F.path s Z' l t).1)-((Z l).1-(Z' l).1)
  let b := fun l r => (F.den s Z l r)⁻¹ • (F.corr s Z l r t).1-(F.den s Z' l r)⁻¹ • (F.corr s Z' l r t).1
  have ha (l : Fin N) : ‖a l‖ ≤ 2*D*scTau N := probe_position_drift s Z Z' P Bs T pad Cf cf D h hexp hD hZ l t ht
  have hb (l r : Fin N) : ‖b l r‖ ≤ D*K := probe_clipped_diff s Z Z' P Bs T pad Cf cf D h hexp hD hD' hZ l r hR hτ t ht
  have he : ((F.dz s Z i j t).1-(F.dz s Z' i j t).1)-(((Z i).1-(Z j).1)-((Z' i).1-(Z' j).1)) = (a i-a j)+(b i j-b j i) := by
    unfold Pred.dz Pred.pred a b
    simp only [Prod.fst_sub,Prod.fst_add]
    have hsmul (q : ℝ) (p : Phase) : (q • p).1 = q • p.1 := rfl
    simp only [hsmul]
    abel
  rw [he]
  calc
    _  ≤  ‖a i-a j‖+‖b i j-b j i‖ := norm_add_le _ _
    _  ≤  (‖a i‖+‖a j‖)+(‖b i j‖+‖b j i‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _  ≤  (2*D*scTau N+2*D*scTau N)+(D*K+D*K) := add_le_add (add_le_add (ha _) (ha _)) (add_le_add (hb _ _) (hb _ _))
    _ = D*(4*scTau N+2*K) := by ring
    _  ≤  _ := (mul_le_mul_of_nonneg_left hsmall hD).trans_eq (by ring)

end ChaosF.Proofs
