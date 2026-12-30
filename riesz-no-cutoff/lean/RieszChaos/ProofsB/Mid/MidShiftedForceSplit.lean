module
public import RieszChaos.ProofsB.Mid.MidN8ForceSplitTriple
public import RieszChaos.ProofsB.Mid.MidMutualSoftSplit
public import RieszChaos.ProofsB.Mid.MidN2Adapter
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- Exact mutual force identity in the shifted residual, including
both soft cutoff transitions and the original annular mean. -/
theorem mid_shifted_mutual_split {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hc : 0<c) (hcB : c ≤ B)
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
/-- Exact frozen-label force decomposition for both translated
derivative differences. It isolates all complementary fourth labels
and both missing-mean contributions for N6–N8. -/
theorem mid_shifted_force_split {N : ℕ} {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hframe : IsVlasovFrame α T f Φ) (hc : 0<c) (hcB : c ≤ B)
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
    mid_shifted_mutual_split (ν:=ν) hframe hc hcB hs (X i) (X k)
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
end RieszChaos.ProofsB
