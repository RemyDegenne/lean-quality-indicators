@[expose] public section

namespace Papers.arxiv_2208_04113

open _root_.LatinSquare

open Matrix

open TauCeti

namespace LatinSuperCube

theorem reflectAxis_involutive {d n : ℕ} (i : Fin d) :
    Function.Involutive (reflectAxis (n := n) i) := reflectAxis_reflectAxis i

end LatinSuperCube
end Papers.arxiv_2208_04113
end
