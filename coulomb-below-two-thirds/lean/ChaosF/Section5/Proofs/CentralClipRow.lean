module
public import ChaosF.Section5.Proofs.CentralClipScalar

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- The exact normalized properties of the two clipped maps used by
the central-shell deterministic comparison. -/
structure CentralClipData {V : Type} [NormedAddCommGroup V] (θ : V→ℝ) (φ : V→V) (C : ℝ) : Prop where
  Cpos : 1≤C
  θrange : ∀ x,0≤θ x ∧ θ x≤1
  θsmall : ∀ x,‖x‖≤1→θ x=0
  φsmall : ∀ x,‖x‖≤1→φ x=x
  φbound : ∀ x,‖φ x‖≤2*centralCapNorm x
  θlip : ∀ x y,|θ x-θ y|≤C*centralCapNorm (x-y)
  φlip : ∀ x y,‖φ x-φ y‖≤C*centralCapNorm (x-y)

theorem central_clip_theta_bound {V : Type} [NormedAddCommGroup V] {θ : V→ℝ} {φ : V→V} {C : ℝ}
    (h : CentralClipData θ φ C) (x : V) : θ x≤(centralCapNorm x)^2 := by
  by_cases hx : ‖x‖≤1
  · rw [h.θsmall x hx]; positivity
  · unfold centralCapNorm
    rw [min_eq_left (le_of_not_ge hx),one_pow]
    exact (h.θrange x).2

/-- Normalized row comparison with all edges retained, at the exact
sum of the small impulses and the large edges. -/
theorem central_clip_at_sum {ι V : Type} [NormedAddCommGroup V]
    (θ : V→ℝ) (φ : V→V) (C : ℝ) (h : CentralClipData θ φ C)
    (J : Finset ι) (a : ι→V) (b : V) (L : ℝ) (hL : 1≤L) (hcard : (J.card:ℝ)≤L) :
    let u := ‖b‖
    let g := centralCapNorm b
    let z := fun i=>centralCapNorm (a i)
    let d := fun i=>(z i)^2
    let D := ∑ i∈J,d i
    let B := ∑ i∈J,d i*(∑ k∈J.erase i,z k)
    let s := b+∑ i∈J,a i
    |θ s-∑ i∈J,θ (a i)|+‖φ s-(b+∑ i∈J,φ (a i))‖≤
      512*C*L^2*(centralF1 u+g*D+B) := by
  intro u g z d D B s
  have hC : 0≤C := zero_le_one.trans h.Cpos
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hL2 : 1≤L^2 := one_le_pow₀ hL
  have hu : 0≤u := norm_nonneg _
  have hg : 0≤g := central_cap_nonneg _
  have hz (i : ι) : 0≤z i := central_cap_nonneg _
  have hz1 (i : ι) : z i≤1 := central_cap_le_one _
  have hd (i : ι) : 0≤d i := sq_nonneg _
  have hD : 0≤D := sum_nonneg fun i _=>hd i
  have hB : 0≤B := sum_nonneg fun i _=>mul_nonneg (hd i) (sum_nonneg fun j _=>hz j)
  have hf : 0≤centralF1 u := central_F1_nonneg hu
  by_cases hu' : 1/4≤u
  · obtain ⟨hF,hF'⟩ := central_F1_large hu'
    have hθ : |θ s-∑ i∈J,θ (a i)|≤1+L := by
      have hsum : 0≤∑ i∈J,θ (a i) := sum_nonneg fun i _=>(h.θrange _).1
      have hsum' : ∑ i∈J,θ (a i)≤L := (sum_le_sum fun i _=>(h.θrange _).2).trans (by simpa using hcard)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (h.θrange _).1,abs_of_nonneg hsum]; linarith [(h.θrange s).2])
    have hφ : ‖φ s-(b+∑ i∈J,φ (a i))‖≤2+u+2*L := by
      have hs : ‖φ s‖≤2 := (h.φbound s).trans (by linarith [central_cap_le_one s])
      have ht : ‖∑ i∈J,φ (a i)‖≤2*L := by
        calc
          _ ≤ ∑ i∈J,‖φ (a i)‖ := norm_sum_le _ _
          _ ≤ ∑ _i∈J,(2:ℝ) := sum_le_sum fun i _=>(h.φbound (a i)).trans (by have := hz1 i; dsimp [z] at this; linarith)
          _ = 2*(J.card:ℝ) := by simp [sum_const,nsmul_eq_mul,mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by norm_num)
      linarith only [norm_sub_le (φ s) (b+∑ i∈J,φ (a i)),norm_add_le b (∑ i∈J,φ (a i)),hs,ht]
    have hcost : 3+u+3*L≤512*C*L^2*centralF1 u := by
      have hCL : 1≤C*L^2 := one_le_mul_of_one_le_of_one_le h.Cpos hL2
      have hL' : L≤C*L^2 := by
        have hh : L≤L^2 := by nlinarith only [mul_le_mul_of_nonneg_left hL hL0.le]
        exact hh.trans (le_mul_of_one_le_left (sq_nonneg L) h.Cpos)
      have hsum : 1+L≤2*(C*L^2) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hF (show 0≤512*C*L^2 by positivity),
        mul_le_mul_of_nonneg_right hCL hf,hF',hsum,show 0≤C*L^2 by positivity,
        mul_le_mul_of_nonneg_right hCL hf, mul_le_mul_of_nonneg_left hF' (show 0≤C*L^2 by positivity)]
    calc
      _ ≤ 3+u+3*L := by linarith only [hθ,hφ]
      _ ≤ _ := hcost.trans (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hg hD]) (by positivity))
  · have hu1 : u≤1 := by linarith
    have hg' : g=u := min_eq_right hu1
    by_cases hsmall : ∀ i∈J,‖a i‖≤1/(2*L)
    · have hcap : 1/(2*L)≤1 := (div_le_one (by positivity)).mpr (by linarith)
      have hsmall' (i : ι) (hi : i∈J) : ‖a i‖≤1 := (hsmall i hi).trans hcap
      have hsum : ‖∑ i∈J,a i‖≤1/2 := (norm_sum_le _ _).trans ((sum_le_sum hsmall).trans (by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤1/(2*L))).trans_eq (by field_simp)))
      have hs : ‖s‖≤1 := by unfold s; linarith [norm_add_le b (∑ i∈J,a i)]
      have hθsum : ∑ i∈J,θ (a i)=0 := sum_eq_zero fun i hi=>h.θsmall _ (hsmall' i hi)
      have hφsum : (∑ i∈J,φ (a i))=∑ i∈J,a i := sum_congr rfl fun i hi=>h.φsmall _ (hsmall' i hi)
      rw [h.θsmall s hs,h.φsmall s hs,hθsum,hφsum]
      simp [s]
      positivity
    · push_neg at hsmall
      obtain ⟨i,hi,ha⟩ := hsmall
      let T := ∑ k∈J.erase i,z k
      have hT : 0≤T := sum_nonneg fun k _=>hz k
      have hmin : centralCapNorm (s-a i)≤g+T := by
        have he : s-a i=b+∑ k∈J.erase i,a k := by
          unfold s
          rw [←sum_erase_add J a hi]
          abel
        rw [he]
        exact (central_cap_add _ _).trans (add_le_add_right (central_cap_sum _ _) _)
      have hθrest : (∑ k∈J.erase i,θ (a k))≤T := by
        exact sum_le_sum fun k _=>(central_clip_theta_bound h (a k)).trans (by
          have hh := mul_le_mul_of_nonneg_left (hz1 k) (hz k)
          nlinarith only [hh])
      have hθrest0 : 0≤∑ k∈J.erase i,θ (a k) := sum_nonneg fun k _=>(h.θrange _).1
      have hθ : |θ s-∑ k∈J,θ (a k)|≤C*(g+T)+T := by
        rw [←sum_erase_add J (fun k=>θ (a k)) hi]
        have he : θ s-((∑ k∈J.erase i,θ (a k))+θ (a i))=(θ s-θ (a i))-(∑ k∈J.erase i,θ (a k)) := by ring
        rw [he]
        exact (abs_sub _ _).trans (add_le_add ((h.θlip _ _).trans (mul_le_mul_of_nonneg_left hmin hC)) (by rwa [abs_of_nonneg hθrest0]))
      have hφrest : ‖∑ k∈J.erase i,φ (a k)‖≤2*T :=
        (norm_sum_le _ _).trans ((sum_le_sum fun k _=>h.φbound (a k)).trans_eq (by unfold T; rw [mul_sum]))
      have hφ : ‖φ s-(b+∑ k∈J,φ (a k))‖≤C*(g+T)+g+2*T := by
        rw [←sum_erase_add J (fun k=>φ (a k)) hi]
        have he : φ s-(b+((∑ k∈J.erase i,φ (a k))+φ (a i)))=(φ s-φ (a i))-(b+∑ k∈J.erase i,φ (a k)) := by abel
        rw [he]
        exact (norm_sub_le _ _).trans (add_le_add ((h.φlip _ _).trans (mul_le_mul_of_nonneg_left hmin hC))
          ((norm_add_le _ _).trans (add_le_add (show ‖b‖≤g by rw [hg']) hφrest))) |>.trans_eq (by ring)
      have hcost : |θ s-∑ k∈J,θ (a k)|+‖φ s-(b+∑ k∈J,φ (a k))‖≤5*C*(g+T) := by
        nlinarith only [hθ,hφ,mul_le_mul_of_nonneg_right h.Cpos hg,mul_le_mul_of_nonneg_right h.Cpos hT,hg,hT]
      have hd' : 1≤4*L^2*d i := central_cap_large_edge (a i) L hL ha.le
      have hdi : d i≤D := single_le_sum (fun j _=>hd j) hi
      have hBi : d i*T≤B := single_le_sum (fun j _=>mul_nonneg (hd j) (sum_nonneg fun k _=>hz k)) hi
      have hsum : g+T≤4*L^2*(g*D+B) := by
        calc
          _ ≤ (4*L^2*d i)*(g+T) := le_mul_of_one_le_left (add_nonneg hg hT) hd'
          _ = 4*L^2*(g*d i+d i*T) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hdi hg) hBi) (by positivity)
      refine hcost.trans ((mul_le_mul_of_nonneg_left hsum (show 0≤5*C by positivity)).trans ?_)
      have hnn : 0≤g*D+B := add_nonneg (mul_nonneg hg hD) hB
      nlinarith only [mul_nonneg (show 0≤492*C*L^2 by positivity) hnn,mul_nonneg (show 0≤512*C*L^2 by positivity) hf]

end ChaosF.Proofs
