module
public import ChaosF.Section5.Proofs.FutureWeightedStep

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Each of the five physical scales is nonnegative, including the
unweighted force-difference scale with CPlus. -/
theorem future_scale_nonneg (N : ℕ) (hN : 2≤N) (ε r : ℝ) (hr : 0≤r) :
    let m := (N:ℝ)*scTau N*r^2
    0≤scH N*CPlus ε (scH N) (scd N) N ∧
    0≤scH N*likelihoodScale N*(charge N/scd N^2+scH N) ∧
    0≤scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*m*scH N) ∧
    0≤scH N*likelihoodScale N*(charge N/scd N^2) ∧
    0≤S4.aStep N*(scH N*m+r) := by
  obtain ⟨hh,hτ,hd,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hAs := zero_le_one.trans (future_aStep_lower N hN).1
  have hD : 0≤scD N := by unfold scD; positivity
  have hO : 0≤Omega ε (scH N) N := by unfold Omega; positivity
  have ha : 0≤a0 (scd N) N := by unfold a0; positivity
  unfold CPlus
  dsimp only
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

/-- One uniform coefficient B L^k for each individual estimate
gives the frozen scale (with the missed-source term counted at most
twice). All five estimates can use the same coefficient. -/
theorem future_final_scale {N : ℕ} (hN : 2≤N) (S : Finset (Fin N))
    (W : Fin N→Fin N→ℝ) (Err Miss Ext Int : Fin N→ℝ) (Hit : Fin N→Fin N→Prop)
    (ε r Cw B : ℝ) (k : ℕ) (hr : 0≤r) (hCw : 0≤Cw) (hB : 0<B)
    (hE : ∀ i∈S,0≤Err i)
    (hW : ∀ i∈S,∀ j∈S.erase i,W i j≤((N:ℝ)*scTau N*r^2)/N+(if Hit i j then Cw else 0))
    (hPoint : ∀ i∈S,Err i≤B*logScale N^k*(Miss i+Ext i+Int i))
    (hSum : ∑ i∈S,Err i≤B*logScale N^k*(scH N*CPlus ε (scH N) (scd N) N))
    (hMiss : (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),Miss i)≤B*logScale N^k*(scH N*likelihoodScale N*(charge N/scd N^2+scH N)))
    (hExt : (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),Ext i)≤B*logScale N^k*
      (scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*((N:ℝ)*scTau N*r^2)*scH N)+scH N*likelihoodScale N*(charge N/scd N^2)))
    (hInt : (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),Int i)≤B*logScale N^k*(S4.aStep N*(scH N*((N:ℝ)*scTau N*r^2)+r))) :
    let m := (N:ℝ)*scTau N*r^2
    (∑ i∈S,∑ j∈S.erase i,W i j*Err i)≤
      (2*(B+3*Cw*B^2))*logScale N^(2*k)*
        (scH N*(CPlus ε (scH N) (scd N) N+S4.aStep N)*m+S4.aStep N*r+
         scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*m*scH N)+
         scH N*likelihoodScale N*(charge N/scd N^2+scH N)) := by
  intro m
  let L := logScale N
  let b := B*L^k
  let U := scH N*CPlus ε (scH N) (scd N) N
  let M := scH N*likelihoodScale N*(charge N/scd N^2+scH N)
  let X := scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*m*scH N)
  let Y := scH N*likelihoodScale N*(charge N/scd N^2)
  let R := S4.aStep N*(scH N*m+r)
  obtain ⟨hh,hτ,hd,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  obtain ⟨hU,hM,hX,hY,hR⟩ := future_scale_nonneg N hN ε r hr
  have hm : 0≤m := by unfold m; positivity
  have hL : 1≤L := mid_logScale_one_le N hN
  have hLk : 1≤L^k := one_le_pow₀ hL
  have hb : 0≤b := by unfold b; positivity [hLk]
  have he := future_weighted_step hN S W Err Miss Ext Int Hit m Cw b b b b b U M (X+Y) R hm hCw hb hU hM (add_nonneg hX hY) hR hE hW hPoint hSum hMiss hExt hInt
  simp only [max_eq_right hb] at he
  have hYY : Y≤M := by
    unfold Y M
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hh.le hp.le)
  have hbase : 0≤m*U+M+X+R := by positivity
  have hscale : m*U+M+(X+Y)+R≤2*(m*U+M+X+R) := by nlinarith only [hYY,hX,hR,mul_nonneg hm hU]
  have hcoef : b+Cw*b*(b+b+b)≤(B+3*Cw*B^2)*L^(2*k) := by
    rw [Nat.mul_comm 2 k,pow_mul]
    have h := mul_le_mul_of_nonneg_left (show L^k≤(L^k)^2 by nlinarith) hB.le
    unfold b
    nlinarith only [h]
  calc
    _ ≤ _ := he
    _ ≤ (b+Cw*b*(b+b+b))*(2*(m*U+M+X+R)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ ((B+3*Cw*B^2)*L^(2*k))*(2*(m*U+M+X+R)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by unfold L U M X R; ring

end ChaosF.Proofs
