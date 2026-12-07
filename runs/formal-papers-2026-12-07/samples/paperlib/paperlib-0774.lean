@[expose] public section

namespace Computability

theorem twoSAT_encode_id :
    ComputableInPolyTime encodeTwoSAT (id : List Bool → List Bool) encodeTwoSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

end Computability
end
