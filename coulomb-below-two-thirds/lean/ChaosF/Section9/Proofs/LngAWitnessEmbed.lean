module

public import ChaosF.Section9.Proofs.LngAWitnessTypes

/-! # Embeddings for the source witness events -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set

def lngA_wemb {N w : ℕ} (D : Block N) (P : Pm) (i : Fin N) (A : Set (Fin w → Phase)) :
    Prop :=
  ∃ e : Fin w ↪ Fin N, (fun j => D.γ 0 (e j)) ∈ A ∧
    ∀ j, e j ∉ D.O ∧ i ∈ lngA_support (lngA_wgraph D P) D (e j)

lemma lngA_wembed {N : ℕ} (hN : 1 ≤ N) (D : Block N) (P : Pm)
    (hcl : Closed D D.O) (hs : ∀ j, j ∉ D.O → (grp D j).card ≤ P.m₀)
    (i : Fin N) (hi : i ∉ D.O) (ho : ¬ Sec D i) (hw : lngA_wpred D P i)
    (S : Set Phase) (hiS : D.γ 0 i ∈ S) :
    lngA_wemb D P i (lngA_wpairs D.φ D.t₀ N (P.Lv N) S) ∨
      lngA_wemb D P i (lngA_wtriples D.φ D.t₀ N (P.Lv N) S) ∨
      lngA_wemb D P i (lngA_wquads D.φ D.t₀ N P.m₀ (P.Lv N) S) := by
  let G := lngA_wgraph D P
  have hsupp {l : Fin N} (hr : G.Reachable i l) : i ∈ lngA_support G D l :=
    lngA_support_mem G D hr (lngA_grp_self D l)
  have hself : i ∈ lngA_support G D i := hsupp SimpleGraph.Reachable.rfl
  obtain ⟨j, hj, hji, hcases⟩ := hw
  rcases hcases with ⟨hsec, hmeet⟩ | ⟨_, hmeet⟩ | ⟨_, hmeet, k, hk, hki, hkj, hm₂⟩
  · have hr : G.Reachable i j := lngA_wreach D P hN hi hj xf le_rfl hmeet
    rcases lngA_witness_sec D hcl hs i j hi hj ho hsec with
      ⟨e, he₀, he₁, hout, he₂, hm⟩ | ⟨e, he₀, he₁, hout, he₂, he₃, hb, hm⟩
    · refine Or.inr (Or.inl ⟨e, ⟨?_, Or.inl ⟨?_, hm⟩⟩, fun l => ⟨hout l, ?_⟩⟩)
      · change D.γ 0 (e 0) ∈ S
        rwa [he₀]
      · change (D.γ 0 (e 0), D.γ 0 (e 1)) ∈ lngA_wedge D.φ D.t₀ N (P.Lv N) xf
        rw [he₀, he₁]
        exact hmeet
      · fin_cases l
        · exact he₀.symm ▸ hself
        · exact he₁.symm ▸ hsupp hr
        · exact lngA_support_mem G D hr he₂
    · refine Or.inr (Or.inr ⟨e, ⟨?_, ?_, hb, hm⟩, fun l => ⟨hout l, ?_⟩⟩)
      · change D.γ 0 (e 0) ∈ S
        rwa [he₀]
      · change (D.γ 0 (e 0), D.γ 0 (e 1)) ∈ lngA_wedge D.φ D.t₀ N (P.Lv N) xf
        rw [he₀, he₁]
        exact hmeet
      · fin_cases l
        · exact he₀.symm ▸ hself
        · exact he₁.symm ▸ hsupp hr
        · exact lngA_support_mem G D hr he₂
        · exact lngA_support_mem G D hr he₃
  · have hr : G.Reachable i j :=
      lngA_wreach D P hN hi hj xDd (by norm_num [xDd, xf, eta]) hmeet
    let v : Fin 2 → Fin N := ![i, j]
    have hv : Function.Injective v := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [v]
    refine Or.inl ⟨⟨v, hv⟩, ⟨hiS, hmeet⟩, ?_⟩
    intro l
    fin_cases l
    · exact ⟨hi, hself⟩
    · exact ⟨hj, hsupp hr⟩
  · have hr : G.Reachable i j :=
      lngA_wreach D P hN hi hj xD (by norm_num [xD, xf, eta]) hmeet
    have hr' : G.Reachable j k := lngA_wreach D P hN hj hk xf le_rfl hm₂
    let v : Fin 3 → Fin N := ![i, j, k]
    have hv : Function.Injective v := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [v]
    refine Or.inr (Or.inl ⟨⟨v, hv⟩, ⟨hiS, Or.inr ⟨hmeet, hm₂⟩⟩, ?_⟩)
    intro l
    fin_cases l
    · exact ⟨hi, hself⟩
    · exact ⟨hj, hsupp hr⟩
    · exact ⟨hk, hsupp (hr.trans hr')⟩

end ChaosF.Proofs
