import Gamelib.Simulation.Siege.Site
import Gamelib.Tactic.Brief.Sieges

/-! Test maps with faults, the range over roads, single numbers of towers and the topic list. -/

namespace GamelibTest.SiegeSite
open Gamelib Siege

private def near (a b : Float) : Bool := (a-b).abs ≤ 1e-6
private def site : Site := {size := ⟨20,12,0⟩, roads := [.through [⟨0,6,0⟩,⟨20,6,0⟩]], skies := [.through [⟨0,2,0⟩,⟨20,2,0⟩]], pads := [⟨5,9,0⟩,⟨10,3,0⟩]}
#guard site.issues == [] && site.level.solids.size == 1+5+2
#guard match ({site with pads := [⟨5,8,0⟩,⟨6,9.5,0⟩,⟨1,9,0⟩]} : Site).issues with | [.beside 0 0 a,.crowded 0 1 b,.border 2] => near a 0.1 && b < 0.1 | _ => false
#guard ({site with roads := [.through [⟨0,6,0⟩]]} : Site).issues.contains (.road 0 .empty)
-- A place three meters beside a road sees eight meters of it at a range of five.
#guard match site.cover 5 with | [[a,b],[c,d]] => near a 8 && near b 0 && near c 8 && near d (2*(24.0).sqrt) | _ => false
#guard (site.shares 5).all (near 0.4) && match site.walks {name := "", health := 1, speed := 20, bounty := 0} 5 with | [a,b] => near a 20 && near b 20 | _ => false
#guard let f := site.field {pads := #[], waves := [], gold := 7}; f.pads == #[(500,900),(1000,300)] && f.ways.map (·.length) == [2000,2000] && f.gold == 7

private def foe : Foe := {name := "", health := 1, speed := 1, bounty := 0, taken := [("fire",50)]}
private def stage (s : Spread) : Stage := {name := "", price := 1, every := 10, range := 1, effect := {damage := 40, harm := "fire"}, spread := s}
#guard (stage .one).power foe == 100 && (stage .one).power foe 0 == 0 && (stage .one).power {foe with layer := "air"} == 0 && {stage .one with every := 0}.power foe == 0
#guard (stage (.ball 160)).power foe 9 == 500 && (stage (.ball 160)).power foe 3 == 300 && (stage .all).power foe 9 == 900
#guard (stage (.chain 2 100 50)).power foe 9 == 175 && (stage (.chain 2 100 50)).power foe 2 == 150 && (stage (.chain 2 70 50)).power foe 9 == 100
#guard ({foes := [{foe with health := 10}], towers := []} : Siege).threat {pads := #[], waves := [[{foe := 0, count := 3}],[{foe := 0, count := 3},{foe := 4}]], gold := 0, growth := 50} == [30,45]

open DesignDoc.Brief in
#guard let l := (MapTopic.sieges ++ MapTopic.mazes ++ MapTopic.campaigns ++ MapTopic.direction).map (·.title); l.eraseDups.length == l.length
end GamelibTest.SiegeSite
