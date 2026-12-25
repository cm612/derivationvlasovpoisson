module
public import ChaosF.Section5.Proofs.BallVisitThird

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

theorem ball_visit_sum_mono {N : ℕ} {D D' : Finset (Fin N)}
    (h : D⊆D') (F : Fin N→Fin N→ℝ) (hn : ∀ i j,0≤F i j) :
    (∑ i∈D'ᶜ,∑ j∈D'ᶜ.erase i,F i j)≤∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,F i j := by
  have hs : D'ᶜ⊆Dᶜ := fun i hi=>Finset.mem_compl.mpr (fun hD=>Finset.mem_compl.mp hi (h hD))
  calc
    _ ≤ ∑ i∈D'ᶜ,∑ j∈Dᶜ.erase i,F i j :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hs) (fun j _ _=>hn i j))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _=>Finset.sum_nonneg fun j _=>hn i j)

set_option maxHeartbeats 750000 in
theorem ball_visits_proof (Bs : ℕ → ℝ) (T pad Cf cf a A CM C' : ℝ) (m' : ℕ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.r ≤ rc N → ∀ y ∈ Icc (scH N) (logScale N ^ m'),
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let Λ := C * logScale N ^ m
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ Λ * likelihoodScale N ∧ ∀ Cs : Finset Pos, (Cs : Set Pos) ⊆ posGrid N → (Cs.card : ℝ) ≤ C' * logScale N ^ m' * likelihoodScale N →
            ((Finset.univ.filter fun i => InBalls y Cs (w i).1).card : ℝ) ≤ Λ * (likelihoodScale N + N * (Cs.card * y ^ 3)) ∧
            (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, if InBalls y Cs (w i).1 then Q.I E N A I.b (w i) (w j) else 0) ≤ Λ * (likelihoodScale N * (1 + Q.m N) + N * (Cs.card * y ^ 3) * Q.m N) ∧
            (Q.Central N → ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, (if InBalls y Cs (w i).1 ∨ InBalls y Cs (w j).1 then
                Q.I E N A I.b (w i) (w j) * ∑ k ∈ (edges (coefA I E back M w) (Q.tc N) i).erase j, edgeD (coefA I E back M w) Q.ell i k else 0) ≤
              Λ * (likelihoodScale N * (1 + Q.m N) + N * (Cs.card * y ^ 3) * Q.m N * (charge N * scH N / Q.ell ^ 2))) := by
  obtain ⟨C₁,hC₁,m₁,N₁,h₁⟩ := ball_visit_first_two Bs T pad Cf cf (a+1) A C' m' (by positivity) hA
  obtain ⟨C₂,hC₂,m₂,N₂,h₂⟩ := ball_visit_third Bs T pad Cf cf (a+1) A CM C' m' (by positivity) hA
  obtain ⟨Cw,hCw,Nw,hw⟩ := visit_weight_parameters T pad Cf cf A hA
  refine ⟨C₁+C₂,by positivity,m₁+m₂,N₁+N₂+Nw,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ hr y hy
  let L := logScale N
  let p := likelihoodScale N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL : 1≤L := by
    unfold L logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hh : (2:ℝ)≤N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hy' : 0<y := (Real.rpow_pos_of_pos hn _).trans_le hy.1
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have hr' : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hm : 0<Q.m N := by unfold Piece.m; positivity
  have hQm : Q.m N/N=scTau N*Q.r^2 := by unfold Piece.m; field_simp
  obtain ⟨_,hWdata⟩ := hw E hE hET N (by omega) hN I.b htT Q.r Q.v₀ Q.v hr' hQ.high hv₀ hv₀v hv hvτ
  have hW (x y : Phase) : 0≤Q.I E N A I.b x y := by
    simpa only [Piece.I,Piece.ell,hQm] using ((hWdata x).1 y).1
  obtain ⟨G₁,hG₁,hD₁⟩ := h₁ E hE hET N (by omega) hN Q hQ I.b htT y hy'
  let Λ₁ := C₁*L^m₁
  let Λ₂ := C₂*L^m₂
  let Λ := (C₁+C₂)*L^(m₁+m₂)
  have hΛ : Λ₁+Λ₂≤Λ := by
    dsimp [Λ₁,Λ₂,Λ]
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hC₁.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hC₂.le)
  have hΛ₁ : Λ₁≤Λ := (le_add_of_nonneg_right (by dsimp [Λ₂]; positivity)).trans hΛ
  have hΛ₂ : Λ₂≤Λ := (le_add_of_nonneg_left (by dsimp [Λ₁]; positivity)).trans hΛ
  have hOcc (Cs : Finset Pos) : 0≤p+N*(Cs.card*y^3) := by positivity
  have hPair (Cs : Finset Pos) : 0≤p*(1+Q.m N)+N*(Cs.card*y^3)*Q.m N := by positivity
  by_cases hc : Q.Central N
  · obtain ⟨G₂,hG₂,hD₂⟩ := h₂ E hE hET N (by omega) hN I hI ht back M hM Q hQ hr hc y hy'
    refine ⟨G₁∩G₂,⟨hG₁.1.inter hG₂.1,?_⟩,?_⟩
    · rw [compl_inter]
      exact (measure_union_le _ _).trans ((add_le_add hG₁.2 hG₂.2).trans (by
        simpa only [one_mul] using confidence_two (a:=a) le_rfl hp))
    · intro w hw _
      obtain ⟨D₁,hc₁,htest₁⟩ := hD₁ w hw.1
      obtain ⟨D₂,hc₂,htest₂⟩ := hD₂ w hw.2
      let D := D₁∪D₂
      have hcard : (D.card:ℝ)≤Λ*p := by
        calc
          _ ≤ (D₁.card:ℝ)+(D₂.card:ℝ) := by exact_mod_cast Finset.card_union_le D₁ D₂
          _ ≤ Λ₁*p+Λ₂*p := add_le_add hc₁ hc₂
          _ = (Λ₁+Λ₂)*p := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hΛ (zero_le_one.trans hp)
      refine ⟨D,hcard,?_⟩
      intro Cs hCs hcardCs
      obtain ⟨hocc,hpair⟩ := htest₁ Cs hCs hcardCs
      refine ⟨hocc.trans (mul_le_mul_of_nonneg_right hΛ₁ (hOcc Cs)),?_,?_⟩
      · exact (ball_visit_sum_mono (Finset.subset_union_left : D₁⊆D)
          (fun i j=>if InBalls y Cs (w i).1 then Q.I E N A I.b (w i) (w j) else 0)
          (fun i j=>by split; exact hW _ _; exact le_rfl)).trans
          (hpair.trans (mul_le_mul_of_nonneg_right hΛ₁ (hPair Cs)))
      · intro _
        have hn' : 0≤p*(1+Q.m N)+N*(Cs.card*y^3)*Q.m N*(charge N*scH N/Q.ell^2) := by unfold charge scH powScale; positivity
        exact (ball_visit_sum_mono (Finset.subset_union_right : D₂⊆D)
          (fun i j=>if InBalls y Cs (w i).1 ∨ InBalls y Cs (w j).1 then
            Q.I E N A I.b (w i) (w j)*∑ k∈(edges (coefA I E back M w) (Q.tc N) i).erase j,
               edgeD (coefA I E back M w) Q.ell i k else 0)
          (fun i j=>by split; exact mul_nonneg (hW _ _) (Finset.sum_nonneg fun k _=>by unfold edgeD; positivity); exact le_rfl)).trans
          ((htest₂ Cs hCs hcardCs).trans (mul_le_mul_of_nonneg_right hΛ₂ hn'))
  · refine ⟨G₁,⟨hG₁.1,?_⟩,?_⟩
    · exact hG₁.2.trans (by gcongr; linarith [show 0≤p by positivity])
    · intro w hw _
      obtain ⟨D,hD,htest⟩ := hD₁ w hw
      refine ⟨D,hD.trans (mul_le_mul_of_nonneg_right hΛ₁ (zero_le_one.trans hp)),?_⟩
      intro Cs hCs hcardCs
      obtain ⟨hocc,hpair⟩ := htest Cs hCs hcardCs
      exact ⟨hocc.trans (mul_le_mul_of_nonneg_right hΛ₁ (hOcc Cs)),
        hpair.trans (mul_le_mul_of_nonneg_right hΛ₁ (hPair Cs)),
        fun h=> (hc h).elim⟩

end ChaosF.Proofs
