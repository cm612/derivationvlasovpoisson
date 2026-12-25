module

public import ChaosF.Section7.Proofs.ArrVisitMass
public import ChaosF.Section7.Proofs.ArrVisitDegree
public import ChaosF.Section7.Proofs.ArrVisitIncidence
public import ChaosF.Section7.Proofs.ArrCoarse
public import ChaosF.Section4.Proofs.TestedAnd

/-! # The speed, degree, and mass bounds for visits -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical MeasureTheory

structure arr_VisitSums {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (κ Λ : ℝ) (S : Finset (Fin N)) : Prop where
  speed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2
  degree : ∀ i ∈ S, (((S.erase i).filter fun j => ∃ t ∈ Icc F.α F.θ,
    ‖(F.rel (L.I.from' b) Z i j t).1‖ ≤ 20*scRf N).card : ℝ) ≤ Λ
  sum : ∀ z ∈ Icc (F.E.ε N) (scRho N),
    ∑ i ∈ S, ∑ j ∈ S.erase i,
      Uw F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j)
      ≤ Λ * (N * scTau N * z)
  square : ∀ z ∈ Icc (F.E.ε N) (scRho N),
    ∑ i ∈ S, ∑ j ∈ S.erase i,
      (Uw F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j))^2
      ≤ Λ * scTau N

theorem arr_visit_sums_of_bins {N : ℕ} (hN : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S' S : Finset (Fin N)) (κ Λ W C : ℝ) (hΛ : 0 ≤ Λ) (hC : 0<C)
    (hε : 0 < F.E.ε N) (hs : S ⊆ S') (hc : F.Coarse (L.I.from' b) Z 20 Λ S')
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ Icc (F.E.ε N) (scRho N),
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
        (F.cgraph (L.I.from' b) Z 20).Adj i j)
    (hv : ∀ i ∈ S, ∀ j ∈ S, spd F L b Z i j ≤ 4*logScale N^2)
    (K : Finset (ℝ × ℝ))
    (hK : ∀ p ∈ K, p.1 ∈ Icc (F.E.ε N) (scRho N) ∧ scBf N/4 ≤ p.2 ∧ p.2 ≤ 4*logScale N^2)
    (hgrid : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ v ∈ Icc (scBf N/2) (4*logScale N^2),
      ∃ p ∈ K, z ≤ p.1 ∧ p.1 ≤ 2*z ∧ p.2 ≤ v ∧ v ≤ 2*p.2)
    (hcard : ∀ p ∈ K,
      let B := (S ×ˢ S).filter fun e =>
        Fine F L b Z (ypos F L b Z) κ p.1 (Icc L.I.b L.T') e.1 e.2 ∧ spd F L b Z e.1 e.2 ≤ 2*p.2
      ∀ D : ℕ, (∀ i, (B.filter fun e => e.1=i ∨ e.2=i).card ≤ D) →
        (B.card:ℝ) ≤ (4*C+2)*((N:ℝ)^2*scTau N*p.1^2*p.2^4)*D)
    (hW : Λ ≤ W) (hW' : K.card*(1024*logScale N^8*((4*C+2)*(2*Λ))) ≤ W) :
    arr_VisitSums F L b Z κ W S := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let A := (4*C+2)*(2*Λ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB p hp := hcard p hp (2*⌊Λ⌋₊)
    (arr_visit_incidence F L b Z S' S κ Λ p.1 p.2 hs hc
      (fun i hi j hj => hf i hi j hj p.1 (hK p hp).1))
  have hmass (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (n : ℕ) (hn' : n=1 ∨ n=2) :=
    arr_visit_mass hN F L b Z S κ z A (hε.trans_le hz.1) hA K
      (fun p hp => ⟨(div_pos hb (by norm_num)).trans_le (hK p hp).2.1,(hK p hp).2.2⟩)
      (fun i hi j hj hv' => hgrid z hz _ ⟨hv'.2.1,hv i hi j hj⟩)
      (fun p hp => (hB p hp).trans (by
        push_cast
        have hD := mul_le_mul_of_nonneg_left (Nat.floor_le hΛ) (show (0:ℝ) ≤ 2 by norm_num)
        have hh := mul_le_mul_of_nonneg_left hD
          (show 0 ≤ (4*C+2)*((N:ℝ)^2*scTau N*p.1^2*p.2^4) by positivity)
        exact hh.trans_eq (by dsimp [A]; ring))) n hn'
  refine ⟨fun i hi => hc.speed i (hs hi),fun i hi =>
    (arr_visit_coarse_degree hs hc i hi).trans hW,?_,?_⟩
  · intro z hz
    have hz₀ := hε.trans_le hz.1
    simpa only [pow_one] using (hmass z hz 1 (Or.inl rfl)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' (by positivity))
        (show 0 ≤ (charge N/z)^1 by unfold charge; positivity)).trans_eq (by
          unfold charge
          field_simp [hn.ne',hz₀.ne']))
  · intro z hz
    have hz₀ := hε.trans_le hz.1
    exact (hmass z hz 2 (Or.inr rfl)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' (by positivity))
        (sq_nonneg (charge N/z))).trans_eq (by
          unfold charge
          field_simp [hn.ne',hz₀.ne']))

theorem arr_visit_sums (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S => arr_VisitSums F L b Z κ Λ S := by
  intro Cl ml Ct mt
  obtain ⟨B,c,hB,hc,m,N₁,hcoarse⟩ := arr_coarse P hP Bs T pad Cf cf (a+1) (by linarith) Cl ml Ct mt
  obtain ⟨C,hC,N₂,htail⟩ := arr_visit_tail_family P hP Bs T pad Cf cf κ hκ (a+1) (by linarith)
  obtain ⟨D,hD,N₃,hgrid⟩ := arr_visit_grid
  obtain ⟨N₄,hdegree⟩ := arr_visit_degree P hP Bs T pad Cf cf κ hκ
  obtain ⟨N₅,hspeed⟩ := arr_visit_speed P Bs T pad Cf cf
  let E := B + D*(4*C+2) + D*1024*(4*C+2)*(2*B)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E,c,hE,hc,m+10,2+N₁+N₂+N₃+N₄+N₅,?_⟩
  intro F N L b hN h hok
  let l := logScale N
  let p := likelihoodScale N
  let Λ := B*l^m
  let W := E*l^(m+10)
  have hn : 2 ≤ N := by omega
  have hl : 1 ≤ l := st_logScale_one hn
  have hp : 1 ≤ p := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hW : Λ ≤ W := by
    dsimp [Λ,W]
    gcongr <;> try omega
    dsimp [E]
    linarith [show 0 ≤ D*(4*C+2) by positivity,
      show 0 ≤ D*1024*(4*C+2)*(2*B) by positivity]
  obtain ⟨K,hK,hK',hparams,hcoverage⟩ := hgrid N (by omega) hn F.E h.env.beta
  obtain ⟨G,hG,hG'⟩ := hcoarse F N L b (by omega) h hok
  obtain ⟨H,hH,hH'⟩ := htail F N L b (by omega) h
    ⟨hok.start,hok.order.trans (hok.suffix.trans hok.stop)⟩ hok.order hok.suffix hok.stop
    K hK' (fun q hq => ⟨(hparams q hq).1,(hparams q hq).2.1⟩)
  refine ⟨G ∩ H,⟨hG.1.inter hH.1,?_⟩,?_⟩
  · rw [compl_inter,one_mul]
    exact (MeasureTheory.measure_union_le _ _).trans
      ((by simpa only [one_mul] using add_le_add hG.2 hH.2 :
        productLaw F.E.f (L.I.from' b) N Gᶜ + productLaw F.E.f (L.I.from' b) N Hᶜ ≤ _).trans
        (confidence_two le_rfl hp))
  · intro Z hZ S₀ hprices hrow
    obtain ⟨O₁,hO₁,hO₁'⟩ := hG' Z hZ.1 S₀ hprices hrow
    obtain ⟨O₂,hO₂,hO₂'⟩ := arr_visit_bins F L b Z κ C hC hn K (hH' Z hZ.2)
    refine ⟨O₁ ∪ O₂, ?_, ?_⟩
    · change (((O₁ ∪ O₂).card : ℝ)) ≤ W*p
      have hO : (((O₁ ∪ O₂).card : ℝ)) ≤ O₁.card + O₂.card := by
        exact_mod_cast Finset.card_union_le O₁ O₂
      have h₂ : (O₂.card:ℝ) ≤ D*(4*C+2)*l^2*p := hO₂.trans (by
        calc
          _ ≤ (D*l^2)*(4*C+2)*p := by gcongr
          _ = _ := by ring)
      refine hO.trans ((add_le_add hO₁ h₂).trans ?_)
      change B*l^m*p + D*(4*C+2)*l^2*p ≤ W*p
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have h₁ := pow_le_pow_right₀ hl (show m ≤ m+10 by omega)
      have h₂ := pow_le_pow_right₀ hl (show 2 ≤ m+10 by omega)
      calc
        _ ≤ B*l^(m+10) + D*(4*C+2)*l^(m+10) := by gcongr
        _ ≤ W := by
          dsimp [W,E]
          rw [add_mul,add_mul]
          exact le_add_of_nonneg_right (by positivity)
    · intro S hS
      have hS₁ : S ⊆ S₀ \ O₁ := fun i hi =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1,
          fun hm => (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ hm)⟩
      have hS₂ : S ⊆ O₂ᶜ := fun i hi => Finset.mem_compl.mpr
        (fun hm => (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ hm))
      obtain ⟨S',hs,hco⟩ := hO₁' S hS₁
      have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
      have hf i hi j hj z hz := (hdegree F N L b (by omega) h hok.order hok.stop Z S' S
        Λ hs hco i hi).1 j hj z hz
      have hv := hspeed F N L b (by omega) h Z S' S Λ hs hco
      refine arr_visit_sums_of_bins hn F L b Z S' S κ Λ W C hΛ hC hε hs hco hf hv K
        hparams hcoverage (hO₂' S hS₂) hW ?_
      calc
        _ ≤ (D*l^2)*(1024*l^8*((4*C+2)*(2*Λ))) := by gcongr
        _ = (D*1024*(4*C+2)*(2*B))*l^(m+10) := by
          dsimp [Λ]
          rw [pow_add]
          ring
        _ ≤ W := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end ChaosF.Proofs
