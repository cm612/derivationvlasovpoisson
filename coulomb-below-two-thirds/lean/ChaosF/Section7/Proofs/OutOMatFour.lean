module
public import ChaosF.Section7.Proofs.OutOMatFourSelected
public import ChaosF.Section7.Proofs.OutOMatFourTrim
public import ChaosF.Section7.Proofs.MatrixRadiusGrid
public import ChaosF.Section7.Proofs.MatrixGridConfidence

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem out_o_mat_four_test (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ S₀ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        matrixTripleSum S
          (fun i j => Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j)
          (Tw F L b Z (Icc F.α F.θ))
          (fun i j k => ∑ l ∈ ((S₀.erase i).erase j).erase k, out_o_mat_near F L b (Z j) (Z l)) ≤
          A * (L.nn * scTau L.nn ^ 3 * L.I.h * rr L) := by
  intro Cl ml Ct mt
  obtain ⟨C,hC,m,N₀,hEvent⟩ := out_o_mat_four_trim_event P Bs T pad Cf cf κ (by linarith)
  obtain ⟨N₁,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  let K := 2*Real.exp 1+8
  let D := 16*(a+31)*K*(2+|Cl|)
  let M := max (ml+2) m
  have hK : 0<K := by unfold K; positivity
  have hD : 0<D := by unfold D; positivity
  refine ⟨D+4*K*C, 1, by positivity, one_pos, M, N₀+N₁+2, ?_⟩
  intro F N L b hN hF hL
  by_cases hO : L.Outer
  swap
  · refine ⟨univ, ⟨MeasurableSet.univ, by simp⟩, fun Z _ S₀ _ _ => ⟨∅, ?_, fun S _ h => (hO h).elim⟩⟩
    have hl : 1 ≤ logScale N := prc_logScale_ge_one hF.two
    have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (by positivity) _
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  let Λ := Cl*logScale N^ml
  obtain ⟨R,hR,hvalid,hcover⟩ := matrix_radius_grid N hF.two F.E hF.env.beta
  let X := N*scTau N^3*L.I.h*rr L
  let U := fun (z : ℝ) (Z : Config N) (t : Fin 4 → Fin N) => out_o_mat_four_actual F L b κ z t Z
  let Q := fun (k : ℕ) (z : ℝ) (Z : Config N) => ∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ), L.I.Prices F.E b Λ₀ S₀ Z →
    ∃ O : Finset (Fin N), (O.card:ℝ) ≤ (1+(⌈Λ₀⌉₊:ℝ))*(4*K*k) ∧ ∀ S⊆S₀\O,
      ∑ t ∈ Finset.univ.filter (fun t : Fin 4→Fin N =>
        (∀ q,t q∈S₀) ∧ t 0∈S ∧ t 1∈S ∧ t 2∈S ∧
        (t 0≠t 3 ∧ L.I.pr F.E b (Z (t 0)) (Z (t 3)) ≤ rr L)), U z Z t ≤
        K*(C*logScale N^m*X)
  obtain ⟨k,hk,hkmax,G,hG,hGrid⟩ := matrix_grid_confidence hF.two a ha R hR
    (productLaw F.E.f (L.I.from' b) N) Q (fun k hk z hz => by
      obtain ⟨G,hG,hp,hZ⟩ := hEvent F N L b Λ (by omega) hF hL hO
        (hpad F N _ (by omega) hF).1 z (hvalid z hz) k hk
      exact ⟨G,hG,hp.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(k:ℝ))])),hZ⟩)
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hprice _
  have hlog := prc_logScale_ge_one hF.two
  have hlog0 := zero_le_one.trans hlog
  have hp : 0≤likelihoodScale N := Real.rpow_nonneg (by positivity) _
  have hceil : (1+(⌈Λ⌉₊:ℝ)) ≤ (2+|Cl|)*logScale N^ml := by
    have hbound : Λ ≤ |Cl| *logScale N^ml := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hlog0 _)
    have habs : 0≤|Cl| *logScale N^ml := by positivity
    have H := (Nat.ceil_lt_add_one habs).le
    have HP : 1 ≤ logScale N^ml := one_le_pow₀ hlog
    have hceil₀ : (⌈Λ⌉₊:ℝ) ≤ (⌈(|Cl| * logScale N^ml)⌉₊:ℝ) := by
      exact_mod_cast Nat.ceil_mono hbound
    linarith only [hceil₀, H, HP]
  let A := fun S : Finset (Fin N) => Finset.univ.filter (fun t : Fin 4→Fin N =>
    (∀ q,t q∈S₀) ∧ t 0∈S ∧ t 1∈S ∧ t 2∈S ∧
      (t 0≠t 3 ∧ L.I.pr F.E b (Z (t 0)) (Z (t 3)) ≤ rr L))
  let B := (1+(⌈Λ⌉₊:ℝ))*(4*K*k)
  obtain ⟨O,hcard,hDel⟩ := matrix_grid_deletion R B
    (fun y O => ∀ S⊆S₀\O, ∑ t∈A S,U y Z t ≤ K*(C*logScale N^m*X))
    (fun y hy => hGrid Z hZ y hy S₀ Λ hprice)
  refine ⟨O,?_,?_⟩
  · have hB : 0≤B := by unfold B; positivity
    calc
      _ ≤ (R.card:ℝ)*B := hcard
      _ ≤ (4*logScale N)*B := mul_le_mul_of_nonneg_right hR hB
      _ ≤ (4*logScale N)*((2+|Cl|)*logScale N^ml*(4*K*((a+31)*likelihoodScale N*logScale N))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold B
        exact mul_le_mul hceil (mul_le_mul_of_nonneg_left hkmax (by positivity))
          (by positivity) (by positivity)
      _ = D*logScale N^(ml+2)*likelihoodScale N := by unfold D; rw [pow_add]; ring
      _ ≤ (D+4*K*C)*logScale N^M*likelihoodScale N := by
        gcongr
        · linarith [mul_pos (mul_pos (show 0<(4:ℝ) by norm_num) hK) hC]
        · exact le_max_left _ _
  intro S hS _ z hz
  obtain ⟨y,hy,hzy,hyz⟩ := hcover z hz
  obtain ⟨O',hO',hybound⟩ := hDel y hy
  have hSS : S ⊆ S₀ := fun i hi => (mem_sdiff.mp (hS hi)).1
  have hSS' : S⊆S₀\O' := fun i hi => mem_sdiff.mpr ⟨hSS hi, fun H => (mem_sdiff.mp (hS hi)).2 (hO' H)⟩
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hq : 0≤charge N := by unfold charge; positivity
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hΘ (x w : Phase) : 0≤matrixTheta F N (L.I.from' b) x w := by
    have hR : 0≤scRf N := Real.rpow_nonneg hn.le _
    unfold matrixTheta coarseB
    exact le_min zero_le_one (mul_nonneg (mul_nonneg hq hτ.le) (integral_nonneg fun _ => by positivity))
  have haux (w : Fin 4→Phase) : 0≤out_o_mat_four_aux F L b w := by
    unfold out_o_mat_four_aux matrixFourWeight
    split_ifs
    · exact mul_nonneg (hΘ _ _) (out_o_mat_near_nonneg F L b _ _)
    · exact le_rfl
  have hU (t : Fin 4→Fin N) : 0≤U z Z t := by
    unfold U out_o_mat_four_actual matrixProbeTuple
    split_ifs
    · exact mul_nonneg (div_nonneg hq (sq_nonneg _)) (haux _)
    · exact le_rfl
  have hz0 : 0<z := (Real.rpow_pos_of_pos hn _).trans_le hz.1
  have hsum : ∑ t∈A S,U z Z t ≤ 4*(∑ t∈A S,U y Z t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => matrix_probe_radius_mono (d := 2) F L b κ z y
      (by linarith) hz0 hzy hyz (out_o_mat_four_aux F L b) haux t Z
  have hX : 0≤X := by
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
    have hh := (ht.trans_le hth).le
    have hr : 0<rr L := (out_o_mat_radius hn L hO) ▸ Real.rpow_pos_of_pos hn _
    unfold X
    positivity
  refine (out_o_mat_four_selected F L b Z κ z S₀ S hprice hSS hU).trans (hsum.trans ?_)
  refine (mul_le_mul_of_nonneg_left (hybound S hSS') (by norm_num)).trans ?_
  calc
    _ = (4*K*C)*logScale N^m*X := by ring
    _ ≤ (D+4*K*C)*logScale N^M*X := by
      gcongr
      · linarith
      · exact le_max_right _ _

end ChaosF.Proofs
