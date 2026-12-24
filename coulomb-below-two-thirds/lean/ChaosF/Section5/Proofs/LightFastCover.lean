module
public import ChaosF.Section5.Proofs.LightPathCover
public import ChaosF.Section5.Proofs.LightNearBounds

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- The union of the arclength covers of the fast sources has
size controlled by the sum of their endpoint speeds. For a slow
receiver in the logarithmic spatial box, all its near impulses
from fast sources vanish outside this union. -/
theorem light_fast_near_cover {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hI : I.Inner)
    (ht : I.InTime E.T) (hh : 0 < I.h) (hh1 : I.h ≤ 1) (hpad : I.h < pad)
    (hbox : logScale N^2+(logScale N^2+Cf+3)*I.h ≤ (N:ℝ)^2)
    (back : Bool) (w : Config N) :
    let F := univ.filter (fun j=>logScale N^2 < ‖(w j).2‖)
    ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧
      (Cs.card:ℝ) ≤ (Cf+3)*∑ j∈F,(1+‖(w j).2‖) ∧
      ∀ i, ‖(w i).1‖ ≤ logScale N^2 → ‖(w i).2‖ ≤ logScale N^2 →
        ¬InBalls (6*(1+Cf)*logScale N^2*I.h) Cs (w i).1 →
        ∀ j∈F,lightNearRaw χ E I back (w i) (w j)=0 := by
  classical
  intro F
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hc : I.b-I.h∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hCf := hE.data.C_pos
  have hL : 1 ≤ logScale N := mid_logScale_one_le N hN
  have hL2 : 1 ≤ logScale N^2 := one_le_pow₀ hL
  have hmesh : lightMesh N ≤ I.h := hI.1.symm ▸ (light_scales N hN).2.2.2
  have hcover (j : Fin N) :
      ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧
        (Cs.card:ℝ) ≤ ‖(w j).2‖+Cf+2 ∧
        ∀ u∈Icc (I.b-I.h) I.b,‖(E.φ u I.b (w j)).1‖ ≤ (N:ℝ)^2-I.h→
          ∃ y∈Cs,‖(E.φ u I.b (w j)).1-y‖ ≤ I.h+lightMesh N := by
    exact light_path_cover N hN (fun u=>(E.φ u I.b (w j)).1) I.b I.h (‖(w j).2‖+Cf)
      hh (add_nonneg (norm_nonneg _) hCf.le) (fun u hu v hv=>light_path_lipschitz hE hh hh1 hb hc (w j) u v hu hv)
  choose C hCgrid hCcard hCcover using hcover
  let Cs := F.biUnion C
  refine ⟨Cs,?_,?_,?_⟩
  · intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact hCgrid j hj
  · calc
      _ ≤ ∑ j∈F,((C j).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ j∈F,(Cf+3)*(1+‖(w j).2‖) := by
        apply sum_le_sum
        intro j _
        exact (hCcard j).trans (by nlinarith [mul_nonneg hCf.le (norm_nonneg (w j).2),norm_nonneg (w j).2])
      _ = _ := by rw [mul_sum]
  · intro i hxi hvi hno j hj
    have hIcc : uIcc (I.from' back) (I.to' back)=Icc I.a I.b := by cases back <;> simp [Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
    have hfar (u : ℝ) (hu : u∈uIcc (I.from' back) (I.to' back)) : 2*I.h < ‖(E.φ u I.b (w i)).1-(E.φ u I.b (w j)).1‖ := by
      by_contra! hdist
      rw [hIcc] at hu
      have hu' : u∈Icc (I.b-I.h) I.b := ⟨by linarith [ht.length,hu.1],hu.2⟩
      have hdisp := coef_endpoint_displacement hE hh hh1 hb hc (w i) u hu'
      have hdisp' := hdisp.trans (mul_le_mul_of_nonneg_left (add_le_add hvi le_rfl) hh.le)
      have hJx : ‖(E.φ u I.b (w j)).1‖ ≤ (N:ℝ)^2-I.h := by
        have he := norm_sub_norm_le ((E.φ u I.b (w j)).1) ((E.φ u I.b (w i)).1)
        rw [norm_sub_rev] at he
        linarith [norm_sub_norm_le ((E.φ u I.b (w i)).1) (w i).1]
      obtain ⟨y,hy,hy'⟩ := hCcover j u hu' hJx
      have hdist' : ‖(w i).1-y‖ ≤ 6*(1+Cf)*logScale N^2*I.h := by
        have he : (w i).1-y= -((E.φ u I.b (w i)).1-(w i).1)+((E.φ u I.b (w i)).1-(E.φ u I.b (w j)).1)+((E.φ u I.b (w j)).1-y) := by abel
        rw [he]
        refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
        rw [norm_neg]
        have hLh := mul_le_mul_of_nonneg_right hL2 hh.le
        have hCfLh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL2 hCf.le) hh.le
        have hpos : 0 ≤ Cf*logScale N^2*I.h := by positivity
        ring_nf at hdisp' hLh hCfLh hpos ⊢
        linarith only [hdisp',hdist,hy',hmesh,hLh,hCfLh,hpos,hh.le]
      exact hno ⟨y,mem_biUnion.mpr ⟨j,hj,hy⟩,hdist'⟩
    have hzero (u : ℝ) (hu : u∈uIcc (I.from' back) (I.to' back)) :
        charge N • radialForce χ (E.K N) I.h ((E.φ u I.b (w i)).1-(E.φ u I.b (w j)).1)=0 := by
      have hχ0 := hχ.outer _ ((le_div_iff₀ hh).2 (hfar u hu).le)
      simp [radialForce,hχ0]
    unfold lightNearRaw impulseVec
    have h1 : (∫ u in I.from' back..I.to' back,charge N • radialForce χ (E.K N) I.h ((E.φ u I.b (w i)).1-(E.φ u I.b (w j)).1))=0 := by
      calc
        _ = ∫ _ in I.from' back..I.to' back,(0:Pos) := intervalIntegral.integral_congr hzero
        _ = _ := by simp
    have h2 : (∫ u in I.from' back..I.to' back,((I.to' back-u)/I.h) • (charge N • radialForce χ (E.K N) I.h ((E.φ u I.b (w i)).1-(E.φ u I.b (w j)).1)))=0 := by
      calc
        _ = ∫ _ in I.from' back..I.to' back,(0:Pos) := intervalIntegral.integral_congr (fun u hu=>by rw [hzero u hu,smul_zero])
        _ = _ := by simp
    rw [h1,h2]; rfl

end ChaosF.Proofs
