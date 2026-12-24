module
public import ChaosF.Section5.Proofs.FutureMaskedSum
public import ChaosF.Section5.Proofs.FutureEndpointLaw

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

set_option maxHeartbeats 700000 in
/-- The exterior contribution of the nonconstant visit weight on a
single actual orientation. The endpoint event is common to all
admissible lists, and uses the original contact-list sources. -/
theorem future_exterior_step_event (T pad Cf cf A a Cl : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf)
    (hA : 1≤A) (ha : 0<a) (hCl : 0≤Cl) (ml : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ k N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ t₀∈Icc 0 T,∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 →
      let U := 20*logScale N^2
      let J := futureVisitMask E t₀ (2*scTau N) (A*r) U (scd N/scH N) U
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t₀ N) G ∧ ∀ w∈G,
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^k*likelihoodScale N ∧
          (∀ i,∑ j∈Oᶜ.erase i,J (w i) (w j)≤C*logScale N^k) ∧
        ∀ I : Step N,I.Inner → I.InTime T → I.b=t₀ → ∀ Z : ℝ→Config N,∀ back,
          I.ref E Z back I.b=w → ∀ δ : ℝ,∀ m₁ : ℕ,∀ S₀ S : Finset (Fin N),
          I.IsContactList E Z δ (Cl*logScale N^ml) m₁ S₀ → S⊆S₀ → Disjoint S O →
          ∀ s : Fin N→ℝ,(∑ i∈S₀,s i^2)≤Cl*logScale N^ml*scH N →
          scH N^2*(∑ i∈S,∑ j∈S.erase i,J (w i) (w j)*
            (∑ l∈S₀.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)*(s i+s l)))≤
          C*logScale N^k*(scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*((N:ℝ)*scTau N*r^2)*scH N)
            +scH N*likelihoodScale N*(charge N/scd N^2)) := by
  obtain ⟨D,C,hD,hC,k,Ne,hEvent⟩ := future_matrix_event_rows T pad Cf cf A a hp hT hcf hA ha
  obtain ⟨Nw,hNw⟩ := visit_tau_small (pad/4) (by positivity)
  let C₁ := 20*Real.exp 1*D^3+64*(a+3)*C*Cl^2+1
  let K := max 30 (k+2*ml)
  let C₂ := C+2*Real.sqrt (C*C₁*Cl)+1
  let K₂ := k+K+ml
  have hC₁ : 0<C₁ := by unfold C₁; positivity
  have hC₂ : 0<C₂ := by unfold C₂; positivity
  refine ⟨C₂,hC₂,K₂,max Ne Nw,?_⟩
  intro E hE hET N hN h2 t₀ ht₀ r hr hm
  let h := scH N
  let d := scd N
  let q := charge N
  let p := likelihoodScale N
  let U := 20*logScale N^2
  let J := futureVisitMask E t₀ (2*scTau N) (A*r) U (d/h) U
  let m := (N:ℝ)*scTau N*r^2
  let Λ := Cl*logScale N^ml
  let L := D*logScale N^10
  let X := C₁*logScale N^K
  let R := C*logScale N^k
  obtain ⟨hh,hτ,hd,hq,hp',hhτ,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  have hl := mid_logScale_one_le N h2
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hX : 0≤X := by unfold X; positivity
  have hR : 0≤R := by unfold R; positivity
  have hm0 : 0≤m := by unfold m; positivity
  have hK₂ : k≤K₂ := by unfold K₂; omega
  have hC' : C≤C₂ := by unfold C₂; linarith [Real.sqrt_nonneg (C*C₁*Cl)]
  have hpoly : C*logScale N^k≤C₂*logScale N^K₂ := mul_le_mul hC' (pow_le_pow_right₀ hl hK₂) (by positivity) hC₂.le
  have hWp (t : ℝ) (ht : t∈Icc 0 h) : t₀-t∈paddedWindow E.T pad := by
    have hw := hNw N (by omega)
    rw [hET]
    exact ⟨by linarith [ht₀.1,ht.2],by linarith [ht₀.2,ht.1]⟩
  have htW : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  -- The event uses the doubled nominal visit horizon; geometric setup
  -- for measurability is available independently of the product draw.
  obtain ⟨G,hG,hGO⟩ := hEvent E hE hET N (by omega) h2 t₀ ht₀ r hr hm
  refine ⟨G,hG,?_⟩
  intro w hw
  obtain ⟨O,hcard,hrow,henergy⟩ := hGO w hw
  refine ⟨O,?_,fun i=>(hrow i).trans hpoly,?_⟩
  · exact hcard.trans (by rw [mul_comm C p, mul_assoc, mul_comm p]; exact mul_le_mul_of_nonneg_right hpoly hp'.le)
  intro I hI hTime hb Z back href δ m₁ S₀ S hS hsub hO s hs
  have hTime' : I.InTime E.T := hET ▸ hTime
  let J' := futureMasked S (fun i j=>J (w i) (w j))
  let B' := futureMasked S₀ (fun i j=>I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j))
  have hWv (t : ℝ) (ht : t∈Icc (-(2*scTau N)) (2*scTau N)) : t₀+t∈paddedWindow E.T pad := by
    have hw := hNw N (by omega)
    rw [hET]; exact ⟨by linarith [ht₀.1,ht.1],by linarith [ht₀.2,ht.2]⟩
  have hJfacts := future_visit_mask_facts hE htW (by positivity : 0≤2*scTau N) hWv (A*r) U (d/h) U
  have hJ0 (x y : Phase) : 0≤J x y := (hJfacts.2.2.1 x y).1
  have hJs (x y : Phase) : J x y=J y x := hJfacts.2.1 x y
  have hdata := future_actual_energy_data hE I hTime' (hI.1 ▸ hh) (hI.2 ▸ hd) Z back δ Λ hΛ m₁ S₀ S O hS hO
    (by rw [hb,hI.1]; exact hWp) J hJ0 hJs
  rw [href] at hdata
  obtain ⟨hJb,hBb,hJd,hBd,hJsy,hBsy,hJO,hBr⟩ := hdata
  have hBb' (i j : Fin N) : 0≤B' i j ∧ B' i j≤futureMatrixKernel E t₀ h d q (w i) (w j) := by
    change 0≤B' i j ∧ B' i j≤futureMatrixKernel E t₀ (scH N) (scd N) (charge N) (w i) (w j)
    rw [← hb,← hI.1,← hI.2]
    exact hBb i j
  have hBr' : ∀ i,∑ j,B' i j≤Λ*(q/d^3) := by
    intro i
    change ∑ j,B' i j≤Λ*(charge N/scd N^3)
    rw [← hI.2]; exact hBr i
  have hM : 0≤Λ*(q/d^3) := by positivity
  have hE' := henergy J' B' hJb hBb' hJd hBd hJsy hBsy hJO (Λ*(q/d^3)) hM hBr'
  have hcoeff₁ : 20*Real.exp 1*L^3≤X := by
    unfold L X C₁
    have hpw := pow_le_pow_right₀ hl (show 30≤K by exact le_max_left _ _)
    calc
      _ = (20*Real.exp 1*D^3)*logScale N^30 := by ring
      _ ≤ (20*Real.exp 1*D^3)*logScale N^K := by gcongr
      _ ≤ _ := by gcongr; linarith [show 0≤64*(a+3)*C*Cl^2 by positivity,show 0≤20*Real.exp 1*D^3 by positivity]
  have hcoeff₂ : 64*(a+3)*R*Λ^2≤X := by
    unfold R Λ X C₁
    calc
      _ = (64*(a+3)*C*Cl^2)*logScale N^(k+2*ml) := by rw [pow_add,pow_mul]; ring
      _ ≤ (64*(a+3)*C*Cl^2)*logScale N^K := by gcongr; exact le_max_right _ _
      _ ≤ _ := by gcongr; linarith [show 0≤64*(a+3)*C*Cl^2 by positivity,show 0≤20*Real.exp 1*D^3 by positivity]
  have hEn : (∑ i : Fin N,(∑ j,J' i j)*((∑ k,B' i k)^2+∑ k,B' i k*(∑ l,B' k l)))≤
      X*((N:ℝ)*m*(q/(h*d^2))^2+p*(q/d^3)^2) := by
    refine hE'.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff₁ (by positivity : 0≤(N:ℝ)*m)) (sq_nonneg (q/(h*d^2)))
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff₂ hp'.le) (sq_nonneg (q/d^3))
    change 20*Real.exp 1*L^3*((N:ℝ)*m)*(q/(h*d^2))^2+64*(a+3)*p*R*(Λ*(q/d^3))^2≤_
    calc
      _ = (20*Real.exp 1*L^3)*((N:ℝ)*m)*(q/(h*d^2))^2+(64*(a+3)*R*Λ^2)*p*(q/d^3)^2 := by ring
      _ ≤ X*((N:ℝ)*m)*(q/(h*d^2))^2+X*p*(q/d^3)^2 := add_le_add h₁ h₂
      _ = _ := by ring
  have hJrow (i : Fin N) : ∑ j,J' i j≤R := by
    unfold J'; rw [future_masked_row]
    split
    · rename_i hi
      have hsub' : S.erase i⊆Oᶜ.erase i := erase_subset_erase _ (fun j hj=>mem_compl.mpr (Finset.disjoint_left.mp hO hj))
      exact (sum_le_sum_of_subset_of_nonneg hsub' (fun j _ _=>hJ0 _ _)).trans (hrow i)
    · exact hR
  have hcs := future_energy_cs h2 J' B' S₀ s R X Λ m hR hX hΛ hm0 (fun i j=>(hJb i j).1) hJrow
    (fun i j=>(hBb' i j).1) hBsy hs hEn
  have he := future_masked_exterior S S₀ hsub (fun i j=>J (w i) (w j))
    (fun i j=>I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)) s
  change h^2*(∑ i : Fin N,(∑ j,J' i j)*∑ l,B' i l*((if i∈S₀ then s i else 0)+(if l∈S₀ then s l else 0)))≤_ at hcs
  rw [he] at hcs
  refine hcs.trans ?_
  have hcoef : 2*Real.sqrt (R*X*Λ)≤C₂*logScale N^K₂ := by
    have he : R*X*Λ=(C*C₁*Cl)*logScale N^K₂ := by unfold R X Λ K₂; rw [pow_add,pow_add]; ring
    rw [he,Real.sqrt_mul (by positivity : 0≤C*C₁*Cl)]
    have hpow : 1≤logScale N^K₂ := one_le_pow₀ hl
    have hsqrt : Real.sqrt (logScale N^K₂)≤logScale N^K₂ := (Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith [hpow, mul_nonneg (sub_nonneg.mpr hpow) (show 0≤logScale N^K₂ by positivity)]⟩
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsqrt (by positivity : 0≤2*Real.sqrt (C*C₁*Cl))).trans
      (mul_le_mul_of_nonneg_right (show 2*Real.sqrt (C*C₁*Cl)≤C₂ by unfold C₂; linarith) (by positivity))
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)
end ChaosF.Proofs
