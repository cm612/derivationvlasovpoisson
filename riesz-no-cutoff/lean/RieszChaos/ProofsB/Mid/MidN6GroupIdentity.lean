module
public import RieszChaos.ProofsB.Mid.MidN6RemainderActual
public import RieszChaos.ProofsB.Mid.MidSumMultiplicity
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- Exact grouping of the distinct four-mark term. Group by i,j,m;
the inner k-sum of the linear part is a single centered vector sum. -/
theorem mid_N6_group_identity {N : ℕ}
    (A F : Phase→Phase→Pos) (g : Phase→Phase→Pos)
    (Z : Config N) (sourceJ : Bool) :
    let a i k := A (Z i) (Z k)
    let c i j m := F (if sourceJ then Z j else Z i) (Z m)
    let d i j := fderiv ℝ (fun v : Pos=>g ((Z i).1,v) (Z j)) (Z i).2
    let diff i j k := g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•a i k) (Z j)-g (Z i) (Z j)
    let rem i j k := diff i j k-d i j ((N:ℝ)⁻¹•a i k)
    midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},⟪diff i j k,c i j m⟫_ℝ)=
      (N:ℝ)⁻¹*midTripleSum (fun i j m=>⟪d i j (∑ k∈Finset.univ \ {i,j,m},a i k),c i j m⟫_ℝ)+
      midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},⟪rem i j k,c i j m⟫_ℝ) := by
  intro a c d diff rem
  have H (i j m : Fin N) : (∑ k∈Finset.univ \ {i,j,m},⟪diff i j k,c i j m⟫_ℝ)=
       (N:ℝ)⁻¹*⟪d i j (∑ k∈Finset.univ \ {i,j,m},a i k),c i j m⟫_ℝ+
       ∑ k∈Finset.univ \ {i,j,m},⟪rem i j k,c i j m⟫_ℝ := by
    rw [map_sum,sum_inner,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have he : diff i j k=(N:ℝ)⁻¹•d i j (a i k)+rem i j k := by
      unfold rem
      rw [map_smul]
      abel
    rw [he,inner_add_left,real_inner_smul_left]
  unfold midTripleSum
  simp_rw [H]
  simp_rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro m hm
  split_ifs <;> simp
end RieszChaos.ProofsB
