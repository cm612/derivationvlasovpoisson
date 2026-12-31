module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2PartsBound

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset Filter
open scoped ENNReal

/- The force splitting at time s uses only the diagonal identity of the
characteristics. Its sampling law can therefore be kept independent of
the profile generating the characteristics. -/
set_option maxHeartbeats 770000 in
theorem cut_shifted_mutual_split {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {g : ℝ → Phase → ℝ} (hframe : IsVlasovFrame α T g Φ) {χ : ℝ → ℝ} (hc : 0<c) (hcB : c ≤ B)
    {s : ℝ} (hs : s∈profileTimeInterval T) (i k : Phase) :
    let R := centredKernel α f χ B c ν Φ s s
    let A (i k : Phase) := midAnnulusRaw α χ c B ν i k
    let U₀ (i k : Phase) := regularisedKernel α χ B (i.1-k.1)
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    rieszKernel α (position i-position k)-R i k=
      U₀ i k+U₁ i k+U₂ i k+∫ y,A i y ∂(vlasovMeasure f s) := by
  intro R A U₀ U₁ U₂
  have H : rieszKernel α (position i-position k)=A i k+U₀ i k+U₁ i k+U₂ i k := mid_mutual_soft_split hc hcB i k
  have he (y : Phase) : rawKernel α χ B c ν Φ s s i y=A i y := by
    rw [mid_N2_raw_eq,hframe.characteristics.identity s hs,hframe.characteristics.identity s hs]
  unfold R centredKernel centring
  simp_rw [he]
  rw [H]
  abel
set_option maxHeartbeats 770000 in
/-- Exact frozen-label force decomposition for both translated
derivative differences. It isolates all complementary fourth labels
and both missing-mean contributions for N6–N8. -/
theorem cut_shifted_force_split {N : ℕ} {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} (hframe : IsVlasovFrame α T g Φ) (hc : 0<c) (hcB : c ≤ B)
    {s : ℝ} (hs : s∈profileTimeInterval T) (X : Config N) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (g gt : Pos →L[ℝ]ℝ) :
    let a := (N:ℝ)⁻¹
    let R := centredKernel α f χ B c ν Φ s s
    let Δ (m : Fin N) := rieszAcceleration α X m-rieszField α f s (position (X m))
    let E (m : Fin N) := rieszField α f s (position (X m))
    let K (m n : Fin N) := rieszKernel α (position (X m)-position (X n))
    let A (i k : Phase) := midAnnulusRaw α χ c B ν i k
    let U₀ (i k : Phase) := regularisedKernel α χ B (i.1-k.1)
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    g (Δ i-a•R (X i) (X k))+gt (Δ j) =
      a*(∑ m∈univ \ {i,j,k}, (g (K i m-E i)+gt (K j m-E j)))+
      a*(g (K i j-3•E i+∫ y,A (X i) y ∂(vlasovMeasure f s))+
        gt (K j i+K j k-3•E j))+
      a*(g (U₀ (X i) (X k))+g (U₁ (X i) (X k))+g (U₂ (X i) (X k))) := by
  intro a R Δ E K A U₀ U₁ U₂
  have Hi := mid_N8_force_split_triple (α:=α) (f:=f) (s:=s) X i j k hij hik hjk
  have Hj := mid_N8_force_split_triple (α:=α) (f:=f) (s:=s) X j i k hij.symm hjk hik
  dsimp only at Hi Hj
  have he : ({j,i,k}:Finset (Fin N))={i,j,k} := by ext m; simp; tauto
  change Δ i=a•(∑ m∈univ \ {i,j,k}, (K i m-E i))+a•(K i j+K i k-3•E i) at Hi
  change Δ j=a•(∑ m∈univ \ {j,i,k}, (K j m-E j))+a•(K j i+K j k-3•E j) at Hj
  rw [he] at Hj
  have HU : K i k-R (X i) (X k)=U₀ (X i) (X k)+U₁ (X i) (X k)+U₂ (X i) (X k)+∫ y,A (X i) y ∂(vlasovMeasure f s) :=
    cut_shifted_mutual_split (f:=f) (ν:=ν) hframe hc hcB hs (X i) (X k)
  have Hi' : Δ i-a•R (X i) (X k)=a•(∑ m∈univ \ {i,j,k}, (K i m-E i))+
      a•(K i j-3•E i+∫ y,A (X i) y ∂(vlasovMeasure f s))+a•(U₀ (X i) (X k)+U₁ (X i) (X k)+U₂ (X i) (X k)) := by
    rw [Hi]
    have hgroup : a•(∑ m∈univ \ {i,j,k}, (K i m-E i))+a•(K i j+K i k-3•E i)-a•R (X i) (X k)=
        a•(∑ m∈univ \ {i,j,k}, (K i m-E i))+a•(K i j+K i k-3•E i-R (X i) (X k)) := by
      rw [add_sub_assoc,←smul_sub]
    rw [hgroup]
    have hV : K i j+K i k-3•E i-R (X i) (X k)=K i j-3•E i+(K i k-R (X i) (X k)) := by abel
    rw [hV,HU]
    generalize hsum : (∑ m∈univ \ {i,j,k}, (K i m-E i))=q
    simp only [smul_add]
    abel
  rw [Hi',Hj]
  simp only [map_add,map_smul,smul_eq_mul,map_sum,sum_add_distrib]
  ring

set_option maxHeartbeats 770000 in
theorem cut_shifted_density_split {N : ℕ} {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} (hframe : IsVlasovFrame α T g Φ) (hc : 0<c) (hcB : c≤B)
    {s : ℝ} (hs : s∈profileTimeInterval T)
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos) (F : Phase → Phase → ℝ) (U : Phase → Phase → Pos)
    (X : Config N) (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    midShiftedResidualDensity α f s p A F U (centredKernel α f χ B c ν Φ s s) X i j k=
      ∑ m : Fin 11,midShiftedDensityParts α c B ν χ f s p A F U X i j k m := by
  let di := midShiftedGDiff p A X i j k false
  let dj := midShiftedGDiff p A X i j k true
  have H := cut_shifted_force_split (f:=f) (χ:=χ) (ν:=ν) hframe hc hcB hs X i j k hij hik hjk di dj
  dsimp only at H
  unfold midShiftedResidualDensity
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,midShiftedDensityParts,Matrix.cons_val_zero,Matrix.cons_val_succ]
  unfold di dj midShiftedGDiff at H
  simp only [Bool.false_eq_true,if_false,if_true] at H
  rw [Finset.sum_add_distrib] at H
  simp only [midShiftedGDiff,Bool.false_eq_true,if_false,if_true,map_add]
  simp only [position,map_add] at H ⊢
  linear_combination H

set_option maxHeartbeats 770000 in
theorem cut_shifted_sum_parts {N : ℕ} {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} (hframe : IsVlasovFrame α T g Φ) (hc : 0<c) (hcB : c ≤ B)
    {s : ℝ} (hs : s∈profileTimeInterval T)
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos) (F : Phase → Phase → ℝ) (U : Phase → Phase → Pos)
    (X : Config N) :
    (N:ℝ)⁻¹*midTripleSum (midShiftedResidualDensity α f s p A F U (centredKernel α f χ B c ν Φ s s) X)=
      ∑ m : Fin 11,(N:ℝ)⁻¹*midTripleSum (fun i j k=>midShiftedDensityParts α c B ν χ f s p A F U X i j k m) := by
  let V := midShiftedResidualDensity α f s p A F U (centredKernel α f χ B c ν Φ s s) X
  let W := midShiftedDensityParts α c B ν χ f s p A F U X
  have hsplit (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      V i j k=∑ m : Fin 11,W i j k m := cut_shifted_density_split (f:=f) hframe hc hcB hs p A F U X i j k hij hik hjk
  change (N:ℝ)⁻¹*midTripleSum V=∑ m : Fin 11,(N:ℝ)⁻¹*midTripleSum (fun i j k=>W i j k m)
  rw [←mul_sum]
  congr 1
  unfold midTripleSum
  let w (m : Fin 11) (i j k : Fin N) := if i≠j ∧ i≠k ∧ j≠k then W i j k m else 0
  have h (i j k : Fin N) : (if i≠j ∧ i≠k ∧ j≠k then V i j k else 0)=∑ m,w m i j k := by
    unfold w
    split_ifs with H
    · exact hsplit i j k H.1 H.2.1 H.2.2
    · simp
  simp_rw [h]
  change (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,∑ m : Fin 11,w m i j k)=∑ m : Fin 11,∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,w m i j k
  calc
    _ = ∑ i : Fin N,∑ j : Fin N,∑ m : Fin 11,∑ k : Fin N,w m i j k := sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>sum_comm))
    _ = ∑ i : Fin N,∑ m : Fin 11,∑ j : Fin N,∑ k : Fin N,w m i j k := sum_congr rfl (fun i _=>sum_comm)
    _ = _ := sum_comm

end RieszChaos.ProofsB
