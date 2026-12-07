public section

namespace Papers.arxiv_2212_05023

noncomputable section

universe u v

theorem MeshNet.eval_se3 :
    {V : Type u} → [Fintype V] → {P : SurfaceMesh3D V → Prop} → {pt : MeshTransport V P} →
    {W₁ W₂ : Type v} → [AddCommGroup W₁] → [Module ℝ W₁] →
    [AddCommGroup W₂] → [Module ℝ W₂] →
    {ρ₁ : Representation ℝ SO2 W₁} → {ρ₂ : Representation ℝ SO2 W₂} →
    (net : MeshNet pt ρ₁ ρ₂) → (g : SE3) → (M : SurfaceMesh3D V) → (hM : P M) →
    (w : MeshGauge M) → (f : V → W₁) →
    net.eval (se3ActMesh g M) (pt.P_se3 hM g) (rotateGauge g w) f = net.eval M hM w f
  | _, _, _, pt, _, _, _, _, _, _, _, _,
      @MeshNet.gemConv _ _ _ _ _ _ _ _ _ _ _ _ r K γ _, g, M, hM, w, f => by
      funext p
      simp only [MeshNet.eval]
      rw [gemConvMsg_se3 pt hM g w r K f]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.pointwise _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.vertexOp _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₂ F₁, g, M, hM, w, f => by
      simp only [MeshNet.eval]
      rw [F₁.eval_se3 g M hM w f, F₂.eval_se3 g M hM w (F₁.eval M hM w f)]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.resBlock _ _ _ _ _ _ _ _ F, g, M, hM, w, f => by
      simp only [MeshNet.eval]
      rw [F.eval_se3 g M hM w f]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.concat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₁ F₂, g, M, hM, w, f => by
      funext p
      simp only [MeshNet.eval]
      rw [F₁.eval_se3 g M hM w f, F₂.eval_se3 g M hM w f]
  | _, _, _, pt, _, _, _, _, _, _, ρ₁, ρ₂,
      @MeshNet.uBlock _ _ _ _ _ _ _ pt_c _ _ _ _ _ _ _ _ incl hP part hpart_se3 sub,
      g, M, hM, w, f => by
      simp only [MeshNet.eval]
      rw [hpart_se3 hM g, poolSignal_se3 pt hM g w incl (part hM) ρ₁ f]
      have hsub_eval :
          sub.eval (submesh (se3ActMesh g M) incl) (hP (pt.P_se3 hM g))
            (restrictGauge (rotateGauge g w) incl) (poolSignal pt hM w incl (part hM) ρ₁ f) =
          sub.eval (submesh M incl) (hP hM) (restrictGauge w incl)
            (poolSignal pt hM w incl (part hM) ρ₁ f) := by
        rw [sub.eval_mesh_congr (submesh_se3ActMesh g M incl) (hP (pt.P_se3 hM g))
          (pt_c.P_se3 (hP hM) g) (restrictGauge (rotateGauge g w) incl)
          (rotateGauge g (restrictGauge w incl)) (fun p ↦ by simp)]
        exact sub.eval_se3 g (submesh M incl) (hP hM) (restrictGauge w incl) _
      rw [hsub_eval, unpoolSignal_se3 pt hM g w incl (part hM) ρ₂]

end
end Papers.arxiv_2212_05023
end
