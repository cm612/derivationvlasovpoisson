module
public import ChaosF.Section7.Proofs.MatrixPrevious

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem matrix_fine_degree_coarse {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ z Λ K : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hκ : 0≤κ) (hκρ : κ*scRho N≤scRf N) (hz : z≤scRho N)
    (S S' : Finset (Fin N)) (hSS : S⊆S') (hCo : F.Coarse (L.I.from' back) Z 20 K S')
    (i : Fin N) (hi : i∈S) :
    (((S.erase i).filter (Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i)).card:ℝ)≤K := by
  have hsub : (S.erase i).filter (Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i)⊆
      F.ccomp (L.I.from' back) Z 20 i := fun j hj=>
    (tasm_fine_adj F L back Z P Bs T pad Cf cf κ z Λ hF hL hκ hκρ hz i j (Finset.mem_filter.mp hj).2).1
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hCo.comp i (hSS hi))

theorem matrix_small_direct_normalized {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ z Λ K A : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hN : 3≤N) (hpad : scTau N≤pad/2) (hsm : 32*Cf*scTau N≤scBf N) (hlog : 10≤Real.log N)
    (S₀ S : Finset (Fin N)) (hspeed : ∀ i∈S,‖(Z i).2‖≤logScale N^2)
    (hK : 0≤K) (hA : 0≤A)
    (hT₀ : ∀ i j,0≤Tw F L back Z (Icc F.α F.θ) i j)
    (hT : ∀ i∈S,∑ k∈S.erase i,Tw F L back Z (Icc F.α F.θ) i k≤K)
    (hW : ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E back (Z i) (Z j)≤scRdir N then
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j else 0)≤A*(N*scRdir N)) :
    ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E back (Z i) (Z j)≤scRdir N then
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j*bn F L back Z S₀ i j*
        ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k else 0)≤
      (8*K*A)*(N*scRdir N*(charge N/(F.E.ε N*scBf N))) := by
  exact (matrix_small_direct_sum F L back Z P Bs T pad Cf cf κ z Λ (A*(N*scRdir N)) K hF hL hN hpad hsm hlog
    S₀ S hspeed hK hT₀ hT hW).trans_eq (by ring)

set_option maxHeartbeats 700000 in
theorem matrix_prepare_bounds {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ z χK ProbeK SmallK A : ℝ) (χ : ℝ→ℝ)
    (S₀ S : Finset (Fin N)) (hN : 2≤N) (hh : 0<L.I.h)
    (hW : ∀ i j,0≤Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
    (hT : ∀ i j,0≤Tw F L back Z (Icc F.α F.θ) i j)
    (hD : ∀ i j,0≤bn F L back Z S₀ i j)
    (hχK : χK≤A) (hProbeK : ProbeK≤A) (hSmallK : SmallK≤A)
    (hz : z∈Icc (F.E.ε N) (scRho N))
    (hProbe : MatrixProbeBounds F L back Z κ z ProbeK S₀ S)
    (hOld : matrixOldQuery χ κ F L back Z 0 χK 0 S₀ S)
    (hSmall : ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E back (Z i) (Z j)≤scRdir N then
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j*bn F L back Z S₀ i j*
      ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k else 0)≤
        SmallK*(N*scRdir N*(charge N/(F.E.ε N*scBf N)))) :
    MatrixBounds F L back Z κ z A S₀ S := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hRdir : 0<scRdir N := by unfold scRdir scRf powScale; positivity
  let W := fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  let T := Tw F L back Z (Icc F.α F.θ)
  let D := bn F L back Z S₀
  have hProbe' := matrix_probe_bounds_mono F L back Z κ z ProbeK A hProbeK hN hh S₀ S hProbe
  have hNold := hOld.2.1 z hz
  have hRold := hOld.2.2 z hz
  have hRold' : (N:ℝ)*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N)=
      scTau N*(scTau N+scTau N*L.I.h/scRf N) := by
    have H : (N:ℝ)*charge N=1 := by unfold charge; exact mul_inv_cancel₀ hn.ne'
    calc
      _=(N*charge N)*(scTau N*(scTau N+scTau N*L.I.h/scRf N)) := by ring
      _=_ := by rw [H,one_mul]
  refine ⟨hProbe'.triple,hProbe'.four,hProbe'.five,?_,?_,?_⟩
  · rw [matrix_triple_sum_nested]
    exact hNold.trans (mul_le_mul_of_nonneg_right hχK (by unfold Restart.sq; positivity))
  · rw [matrix_triple_sum_nested,hRold']
    exact hRold.2.trans (mul_le_mul_of_nonneg_right hχK (by positivity))
  · have H := matrix_direct_split S W T D (fun i j=>L.I.pr F.E back (Z i) (Z j)) (scRdir N) hW hT hD
    have H1 := hRold.1.trans (mul_le_mul_of_nonneg_right hχK (sq_nonneg _))
    have H2 := hSmall.trans (mul_le_mul_of_nonneg_right hSmallK (by positivity))
    exact H.trans ((add_le_add H1 H2).trans_eq (by ring))

end ChaosF.Proofs
