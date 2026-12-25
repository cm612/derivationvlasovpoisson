module
public import ChaosF.Section5.Proofs.MidLinearUniform
public import ChaosF.Section5.Proofs.MidLinearColourRecovery

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

theorem mid_clip_array_sum {N : ℕ} (C : Phase→Phase→Phase×ℝ) (w : Config N) (i : Fin N) :
    (∑ k,midClipArray C w i k)=∑ k∈univ.erase i,C (w i) (w k) := by
  calc
    _ = ∑ k∈univ.erase i,midClipArray C w i k := by
      have h := sum_erase_add univ (midClipArray C w i) (mem_univ i)
      rw [show midClipArray C w i i=0 by simp [midClipArray],add_zero] at h
      exact h.symm
    _ = _ := sum_congr rfl fun k hk=>by simp [midClipArray,(mem_erase.mp hk).1.symm]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the signed and positive tests on one retained list,
from the exact uniform probability bad-colour fraction and the
fixed-array Rademacher guard. The actual clipped repeated-source
term is reinserted without capping it by ell. -/
theorem mid_linear_point {N : ℕ} (hN : 2≤N) (μ : Measure Phase)
    (W : Phase→Phase→ℝ) (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (U ell Cg J Γ B D₂ L M t Λ b h Lc ε δ Tcrude : ℝ)
    (hU : 0≤U) (hell : 0<ell) (hCg : 0≤Cg) (hL : 0≤L) (hM : 0≤2*M+t)
    (hΛ : 1≤Λ) (hb : 0≤b) (hh : 0≤h) (hLc : 0≤Lc) (hε : 0≤ε) (hTc : 0≤Tcrude)
    (hW : ∀ x y,0≤W x y) (hGb : ∀ x y,‖G x y‖≤Cg*(U/ell)*W x y)
    (hB : Λ*(1+Lc)*b≤B) (hD₂ : 2*Λ*(1+Lc^2)*h≤D₂)
    (S : Finset (Fin N)) (w : Config N)
    (hrow : ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J)
    (hgram : ∀ i∈S,∑ j∈S,visitGram μ N (fun x y=>‖G x y‖) (w i) (w j)≤Γ)
    (hfull : ∀ i∈S,‖∑ k∈univ.erase i,C (w i) (w k)‖≤Λ*b)
    (hfullSq : ∑ i∈S,‖∑ k∈univ.erase i,C (w i) (w k)‖^2≤Λ*h)
    (hrowSq : ∀ i∈S,∑ k,‖midClipArray C w i k‖^2≤Λ*b^2)
    (hTotSq : ∑ i∈S,∑ k,‖midClipArray C w i k‖^2≤Λ*h)
    (hdiag : centralOffSum S (fun i j=>U/ell*W (w i) (w j)*‖C (w i) (w j)‖)≤δ)
    (hfrac : 7*(N:ℝ)*(2*Real.exp (2-Lc))≤ε)
    (hbad : ((univ.filter (fun c : Fin N→Bool=>w∈MidLinearBad μ W G C U ell S c J Γ B D₂ L M t)).card:ℝ)≤ε*2^N)
    (hcrude : ∀ c, |midColumnTotal (midLinearColumn G C S c) S c w|≤Tcrude ∧
       midColumnTotal (midPositiveColumn W C U ell S c) S c w≤Tcrude) :
    |∑ i∈S,∑ j∈S.erase i,G (w i) (w j) (∑ k∈univ.erase i,C (w i) (w k)).1|≤
      8*(L+2*ε*Tcrude)+Cg*δ ∧
    centralOffSum S (fun i j=>U*W (w i) (w j)*F0 (‖∑ k∈univ.erase i,C (w i) (w k)‖/ell))≤
      8*(2*M+t+2*ε*Tcrude)+2*δ := by
  let aa := midClipArray C w
  have haa (i : Fin N) : aa i i=0 := by simp [aa,midClipArray]
  obtain ⟨Bad,hBad,hGuard⟩ := mid_colour_class_guard aa S Λ b h Lc hΛ hb hh hLc
    (fun i hi=>by rw [show (∑ k,aa i k)=_ from mid_clip_array_sum C w i]; exact hfull i hi)
    (by simp_rw [aa,mid_clip_array_sum]; exact hfullSq) hrowSq hTotSq
  have hBad' : (Bad.card:ℝ)≤ε*2^N := by
    have hSc : (S.card:ℝ)≤N := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin N)
    have h := mul_le_mul_of_nonneg_right hSc (show 0≤7*((2:ℝ)^N*(2*Real.exp (2-Lc))) by positivity)
    calc
      _ ≤ 7*(S.card:ℝ)*((2:ℝ)^N*(2*Real.exp (2-Lc))) := hBad
      _ ≤ 7*(N:ℝ)*((2:ℝ)^N*(2*Real.exp (2-Lc))) := by nlinarith only [h]
      _ = (7*(N:ℝ)*(2*Real.exp (2-Lc)))*2^N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (by positivity)
  let good := fun c : Fin N→Bool=>c∉Bad ∧ w∉MidLinearBad μ W G C U ell S c J Γ B D₂ L M t
  have hg (c : Fin N→Bool) (hc : good c) :
      |midColumnTotal (midLinearColumn G C S c) S c w|≤L ∧
      midColumnTotal (midPositiveColumn W C U ell S c) S c w≤2*M+t := by
    have hGeom : MidLinearGeometry μ W (fun x y=>‖G x y‖) C S c J Γ B D₂ w :=
      ⟨hrow,hgram,fun i hi=>((hGuard c hc.1).1 i hi).trans hB,(hGuard c hc.1).2.trans hD₂⟩
    refine ⟨?_,?_⟩
    · by_contra hn; exact hc.2 ⟨hGeom,Or.inl (lt_of_not_ge hn).le⟩
    · by_contra hn; exact hc.2 ⟨hGeom,Or.inr (lt_of_not_ge hn).le⟩
  have hbad' : ((univ.filter (fun c=>¬good c)).card:ℝ)≤(2*ε)*2^N := by
    have he : univ.filter (fun c=>¬good c)=Bad∪univ.filter (fun c=>w∈MidLinearBad μ W G C U ell S c J Γ B D₂ L M t) := by
      ext c; simp [good]; tauto
    rw [he]
    have h : ((Bad∪univ.filter (fun c=>w∈MidLinearBad μ W G C U ell S c J Γ B D₂ L M t)).card:ℝ)≤
        (Bad.card:ℝ)+(univ.filter (fun c=>w∈MidLinearBad μ W G C U ell S c J Γ B D₂ L M t)).card := by exact_mod_cast Finset.card_union_le _ _
    nlinarith only [h,hBad',hbad]
  have hlin := central_distinct_from_colours hN (fun x y z=>G x y (C x z).1) S w good L Tcrude (2*ε) hL hTc (by positivity)
    (fun c hc=>by rw [←mid_linear_colour_eq]; exact (hg c hc).1)
    (fun c=>by rw [←mid_linear_colour_eq]; exact (hcrude c).1) (by convert hbad' using 2; congr 1; ext c; simp)
  have hdiagG : |centralOffSum S (fun i j=>G (w i) (w j) (C (w i) (w j)).1)|≤Cg*δ := by
    unfold centralOffSum at *
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i∈S,∑ j∈S.erase i,Cg*(U/ell*W (w i) (w j)*‖C (w i) (w j)‖) := by
        apply sum_le_sum; intro i _
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum; intro j _
        have hnorm : ‖(C (w i) (w j)).1‖≤‖C (w i) (w j)‖ := le_max_left _ _
        exact ((G (w i) (w j)).le_opNorm _).trans
          ((mul_le_mul (hGb _ _) hnorm (norm_nonneg _) (by positivity [hW (w i) (w j)])).trans_eq (by ring))
      _ = Cg*(∑ i∈S,∑ j∈S.erase i,U/ell*W (w i) (w j)*‖C (w i) (w j)‖) := by simp_rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiag hCg
  constructor
  · rw [mid_linear_full_row]
    exact (abs_add_le _ _).trans (add_le_add hlin hdiagG)
  · let W' := fun i j=>U*W (w i) (w j)
    have hW' (i j : Fin N) : 0≤W' i j := mul_nonneg hU (hW _ _)
    have hpos := mid_positive_colour_from_good hN W' hW' aa haa S (fun x=>F0 (2*‖x‖/ell)) (fun x=>F0 (4*‖x‖/ell))
      (fun x y=>by simpa only [show (2:ℝ)*2=4 by norm_num] using mid_F0_sum_majorant ell 2 hell (by norm_num) x y)
      good (2*M+t) Tcrude (2*ε) hM hTc (by positivity)
      (fun c hc=>by rw [←mid_positive_colour_eq]; exact (hg c hc).2)
      (fun c=>by rw [←mid_positive_colour_eq]; exact (hcrude c).2) (by convert hbad' using 2; congr 1; ext c; simp)
    have hdiag' : centralOffSum S (fun i j=>W' i j*‖C (w i) (w j)‖/ell)≤δ := by
      convert hdiag using 1
      apply congrArg (centralOffSum S); funext i j; unfold W'; ring
    exact (mid_positive_full_row C w W' hW' ell hell S).trans (add_le_add hpos (mul_le_mul_of_nonneg_left hdiag' (by norm_num)))

end ChaosF.Proofs
