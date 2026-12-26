import VersoManual
import Gamelib.Presentation.EchoSearch
import Gamelib.Presentation.RoomAudio
import Gamelib.Presentation.SpatialAudio.Acoustics
import Gamelib.Presentation.SpatialAudio.Mounted
import Gamelib.Presentation.SpatialAudio.Pan
import Gamelib.Presentation.SpatialAudio.Slide
import Gamelib.Presentation.SpatialAudio.Travel
import Gamelib.Presentation.SpatialAudio.Window
import Gamelib.Time.UnitClock
import Gamelib.Time.UnitPlayback

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Sound in space" =>
%%%
tag := "audio-space"
%%%

* Distance: {ref "audio-distance-gain"}[gain by distance] and {ref "audio-moving-listener"}[a listener who moves].
* Walls: {ref "audio-barriers"}[barriers], {ref "audio-band-reflections"}[reflections] and {ref "audio-room-path"}[a path through a door].
* Speakers: {ref "audio-stereo-pan"}[stereo] and {ref "audio-four-outputs"}[four outputs].

# Set distance gain for a passing sound
%%%
tag := "audio-distance-gain"
%%%

A tram bell plays at its authored gain through one metre and falls silent at three metres. The listener stands two metres from the track. Find the peak gain as the tram moves from X = -2 to X = 4.

Import `Gamelib.Presentation.SpatialAudio.Slide`.

```lean
namespace AudioExamples.Tram
open Gamelib

def curve : DistanceGain := ⟨1,3,by decide,by decide⟩
def bell : Audio String String Rat := ⟨"bell","street",4/5⟩
#guard (bell.spatial curve ⟨0,2,0⟩ ⟨0,0,0⟩).gain == 1/2

def scene : Assembly String String Unit :=
  [⟨⟨"listener","",()⟩,[⟨"track","tram"⟩]⟩,⟨⟨"tram","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "listener","track","tram" => some {
      start := {socket := {position := ⟨-2,2,0⟩}}, socketEnd := ⟨4,2,0⟩ }
  | _,_,_ => none

def path : SpatialAudio String := {curve, source := ["track"], listener := []}
#guard (path.sample scene "listener" (Assembly.slideFrames motion 0)).toOption == some (1/8)
#guard (path.peak scene "listener" motion).toOption == some (1/3,5/8)
end AudioExamples.Tram
```

{name Gamelib.DistanceGain}`DistanceGain` uses linear gain multipliers. Between the two radii the multiplier decreases linearly with squared distance. At two metres it equals (9 − 4) / (9 − 1) = 5/8. {name Gamelib.Audio.spatial}`Audio.spatial` multiplies the authored gain by this factor and preserves the clip and bus. Use {name Gamelib.DistanceGain.check}`DistanceGain.check` for runtime inputs. The inner radius must be nonnegative and smaller than the outer radius.

{name Gamelib.SpatialAudio.sample}`SpatialAudio.sample` resolves both paths under the same root. The local points default to the model origins. A left placement error identifies the source path and a right error identifies the listener path.

{name Gamelib.SpatialAudio.sample_positive_iff}`SpatialAudio.sample_positive_iff` requires two resolved mounts strictly inside the outer radius of one another. At exactly three metres the distance multiplier is zero, even though {name Gamelib.SpatialAudio.mounts}`SpatialAudio.mounts` uses an inclusive contact limit of three metres. A missing mount returns an error. Use `Gamelib.Presentation.SpatialAudio.Source` for single-pose samples.

{name Gamelib.SpatialAudio.peak}`SpatialAudio.peak` returns a fraction of the {ref "assets-slide-contact"}[linear slide] and the distance multiplier there. The bell reaches a gain of 1/2 one third of the way through. If several fractions share the peak, the result selects the closest approach. {name Gamelib.SpatialAudio.reaches_iff}`SpatialAudio.reaches_iff` checks a threshold on the multiplier. Fades, occlusion and bus volume are separate inputs to the final mix.

# Muffle a sound behind a door
%%%
tag := "audio-barriers"
%%%

A chime sits four units from the listener. A door transmits half the gain and a curtain transmits three quarters. Both lie inside the full-gain radius. Opening the door removes its box from the scene.

Import `Gamelib.Presentation.SpatialAudio.Mounted`.

```lean
namespace AudioExamples.Door
open Gamelib

def room : Assembly String String Unit :=
  [⟨⟨"listener","",()⟩,[⟨"hall","chime"⟩]⟩,⟨⟨"chime","",()⟩,[]⟩]

def joint : String → String → String → Option Joint3
  | "listener","hall","chime" => some {socket := {position := ⟨4,0,0⟩}}
  | _,_,_ => none

def sound : SpatialAudio String :=
  {curve := {inner := 4, outer := 8}, source := ["hall"], listener := []}

def door : AudioBarrier :=
  {bounds := ⟨⟨1,-1,-1⟩,⟨2,1,1⟩⟩, transmission := 1/2}
def curtain : AudioBarrier :=
  {bounds := ⟨⟨3,-1,-1⟩,⟨3,1,1⟩⟩, transmission := 3/4}

#guard (sound.through room "listener" joint {} [door,curtain]).toOption == some (3/8)
#guard (sound.through room "listener" joint {} [curtain]).toOption == some (3/4)
#guard (AudioBarrier.crossings [door,curtain] ⟨4,0,0⟩ ⟨0,0,0⟩).map
  (fun row => (row.2.first,row.2.last)) == [(1/2,3/4),(1/4,1/4)]
end AudioExamples.Door
```

{name Gamelib.SpatialAudio.through}`SpatialAudio.through` places the source and listener using the supplied root pose. It multiplies the {ref "audio-distance-gain"}[distance gain] by the transmission of each intersected world-space box. Each list entry contributes once, including duplicates. This calculation covers the direct path with one transmission per barrier.

{name Gamelib.AudioBarrier.crossings}`AudioBarrier.crossings` reports fractions along the segment from source to listener in input order. {name Gamelib.Box3.clipSegment}`Box3.clipSegment` includes both endpoints and all faces. A planar curtain or a single grazing contact can therefore reduce the gain. Use the same length unit for integer box corners and rational source and listener positions.

# Muffle frequency bands and time a reflected sound
%%%
tag := "audio-band-reflections"
%%%

A chime at coordinate 0 reaches the listener at 2 through a door at 1. The door passes half the bass and a quarter of the treble. A wall at 3 reflects half the incident gain back to the listener. Sound travels one unit per tick.

Import `Gamelib.Presentation.SpatialAudio.Acoustics`.

```lean
namespace AudioExamples.Hall
open Gamelib

inductive Band where
  | bass
  | treble

def room : Acoustics Band where
  curve := {inner := 3, outer := 8}
  travel := {speed := 1}
  barriers band :=
    let door : AudioBarrier := {bounds := ⟨⟨1,-1,-1⟩,⟨1,1,1⟩⟩, transmission := 1/2}
    match band with
    | .bass => [door]
    | .treble => [{door with transmission := 1/4, range := by decide +kernel}]

def chime : Vector3 := ⟨0,0,0⟩
def listener : Vector3 := ⟨2,0,0⟩
def wall : Vector3 := ⟨3,0,0⟩
def timing (tap : SoundTap) := (tap.delay,tap.gain)

#guard timing (room.direct .bass chime listener) == (2,1/2)
#guard timing (room.direct .treble chime listener) == (2,1/4)

def echo := room.reflected .bass chime wall listener (1/2)
#guard echo.map timing == some (4,1/4)
#guard (echo.bind fun tap => tap.reverb 3 (1/2) 2).map (List.map timing) ==
  some [(7,1/8),(10,1/16)]
#guard (echo.bind fun tap => tap.reverb 3 1 2).isNone
end AudioExamples.Hall
```

{name Gamelib.Acoustics.direct}`Acoustics.direct` uses the barriers for the selected band. Supply the bounce point to {name Gamelib.Acoustics.reflected}`Acoustics.reflected`. Each leg applies its own distance gain and barrier losses and rounds travel up to whole ticks. Here only the outbound leg crosses the door.

{name Gamelib.SoundTap.reverb}`SoundTap.reverb` returns the requested number of repeats after the echo. Delays count from the original emission. Spacing must be positive and feedback must be at least zero and less than one.

# Place a video cue on an audio clock
%%%
tag := "audio-unit-clock"
%%%

The video runs at `30000/1001` frames per second. Playback starts 125 milliseconds earlier at 48,000 ticks per second. Video frame 5 falls exactly 8,008 ticks after the video begins. Frame 1 falls between ticks.

Import `Gamelib.Time.UnitClock`.

```lean
namespace AudioExamples.Film
open Gamelib Gamelib.UnitClock

def video : UnitClock Frame := {rate := ⟨30000/1001⟩, origin := seconds ⟨125⟩}
def audio : UnitClock Tick := {rate := ⟨48000⟩}
def impact : Cue Nat String String := ⟨7,"fx","impact"⟩

#guard video.convert? audio ⟨0⟩ == some ⟨6000⟩
#guard video.cue? audio ⟨⟨1⟩,impact⟩ == none
#guard video.cue? audio ⟨⟨5⟩,impact⟩ == some ⟨14008,impact⟩

inductive Meter
def speed : Rate Meter Second := ⟨6⟩
#guard video.distance speed ⟨5⟩ == ⟨1001/1000⟩
end AudioExamples.Film
```

{name Gamelib.UnitClock.convert?}`UnitClock.convert?` uses absolute timestamps. {name Gamelib.UnitClock.cue?}`UnitClock.cue?` keeps the original cause, channel and asset when the time fits the playback grid. For travel at six meters per second, {name Gamelib.UnitClock.distance}`UnitClock.distance` uses only the elapsed frame count. The initial offset adds no distance.

# Convert a timeline and its velocity
%%%
tag := "audio-unit-playback"
%%%

At video frame 12, a bell rings and a cart engine cuts out. Both cues must land on tick 30 of a 60 Hz clock in that order.

Import `Gamelib.Time.UnitPlayback`.

```lean
namespace AudioExamples.Cart
open Gamelib Gamelib.UnitClock

def frames : UnitClock Frame := {rate := ⟨24⟩}
def ticks : UnitClock Tick := {rate := ⟨60⟩}
def track : Timeline (Quantity Frame) String :=
  [⟨⟨0⟩,"engine"⟩,⟨⟨12⟩,"bell"⟩,⟨⟨12⟩,"stop"⟩]
#guard frames.playback? ticks ⟨12⟩ track ==
  some (30,[⟨0,"engine"⟩,⟨30,"bell"⟩,⟨30,"stop"⟩])
#guard frames.playback? ticks ⟨12⟩ track.reverse == none
#guard frames.playback? ticks ⟨13⟩ track == none
#guard frames.timelineIssue? ticks (track ++ [⟨⟨13⟩,"late"⟩]) == some ⟨3,⟨13⟩,⟨65/2⟩⟩

inductive Meter
def motion : Velocity3 Meter Second := ⟨⟨3⟩,⟨-1⟩,⟨0⟩⟩
#guard (motion.perSample ticks).displacement ⟨30⟩ == ⟨⟨3/2,-1/2,0⟩⟩
end AudioExamples.Cart
```

{name Gamelib.UnitClock.timelineIssue?}`UnitClock.timelineIssue?` locates the fourth event at frame 13. Its target position lies halfway between ticks 32 and 33.

{name Gamelib.UnitClock.timeline?}`UnitClock.timeline?` converts each position and preserves input order. {name Gamelib.UnitClock.playback?}`UnitClock.playback?` also checks chronology and the inclusive stop. Frame 13 falls between ticks, so the final conversion fails even though all three events line up. {name Gamelib.Velocity3.perSample}`Velocity3.perSample` converts meters per second to meters per tick.

# Trace two reflections across a doorway
%%%
tag := "audio-room-path"
%%%

The hall carries sound two units per tick. Beyond the doorway, the chamber carries it one unit per tick. The first bounce retains half the gain and the second retains a third. Keep all legs inside the full-gain radius.

Import `Gamelib.Presentation.RoomAudio`.

```lean
namespace AudioExamples.Doorway
open Gamelib

def hall : Acoustics Unit := ⟨{inner := 4,outer := 5},{speed := 2},fun _ => []⟩
def chamber := {hall with travel := {speed := 1}}
def path : List (RoomAudio.Leg Unit) :=
  [{room := hall,destination := ⟨3,0,0⟩,retention := 1/2},
   {room := hall,destination := ⟨3,1,0⟩},
   {room := chamber,destination := ⟨5,1,0⟩,retention := 1/3},
   {room := chamber,destination := ⟨5,1,1⟩}]
def received := (RoomAudio.path () ⟨0,0,0⟩ path).2
#guard received.delay == 6 && received.gain == 1/6
#guard RoomAudio.doppler? hall.travel (1/2) 1 == some 2
#guard RoomAudio.doppler? hall.travel 2 0 == none
end AudioExamples.Doorway
```

{name Gamelib.RoomAudio.path}`RoomAudio.path` rounds each travel time up before adding the four delays. The doorway contributes no extra loss. For a separate direct sound in the hall, {name Gamelib.RoomAudio.doppler?}`RoomAudio.doppler?` doubles the frequency when the source approaches at half a unit per tick and the listener approaches at one. Both radial speeds must stay below sound speed in magnitude.

# Find the first echo between two walls
%%%
tag := "audio-echo-search"
%%%

Place parallel reflecting patches at X coordinates 0 and 4. Both single reflections arrive after seven ticks. The left wall wins because it comes first in the list.

Import `Gamelib.Presentation.EchoSearch`.

```lean
namespace AudioExamples.Corridor
open Gamelib RoomAudio

def room : Acoustics Unit := ⟨{inner := 10,outer := 11},{speed := 1},fun _ => []⟩
def left : Reflector :=
  {point := ⟨0,0,0⟩,normal := {axis := ⟨1,0,0⟩},
   bounds := ⟨⟨0,0,0⟩,⟨0,4,0⟩⟩,retention := 1/2}
def right : Reflector :=
  {point := ⟨4,0,0⟩,normal := {axis := ⟨-1,0,0⟩},
   bounds := ⟨⟨4,0,0⟩,⟨4,4,0⟩⟩,retention := 1/3}
def source : Vector3 := ⟨1,0,0⟩
def ear : Vector3 := ⟨3,4,0⟩

#guard (firstEcho? room () source ear [left,right] 2).map (·.points) == some [⟨0,1,0⟩]
#guard (echoes room () source ear [left,right] 2).map (·.tap.delay) == [7,7,9,13]
#guard (echo? room () source ear [left,right]).map (·.tap.gain) == some (1/6)
end AudioExamples.Corridor
```

{name Gamelib.RoomAudio.echo?}`RoomAudio.echo?` mirrors the source through one proposed sequence and traces the reflection points back from the listener. {name Gamelib.RoomAudio.echoes}`RoomAudio.echoes` tries every sequence from one bounce up to the limit and discards silent paths. Search cost grows exponentially with the limit. Use small limits and nearby patches. Specify transmission barriers separately.

# Pan a sound as the listener turns
%%%
tag := "audio-stereo-pan"
%%%

A bell hangs two units to the listener's right. A screen transmits half its gain. The pan reaches a single channel at four units, so the right channel receives three quarters of the transmitted gain. Turning the listener around swaps the channels.

Import `Gamelib.Presentation.SpatialAudio.Mounted`.

```lean
namespace AudioExamples.Turn
open Gamelib

def scene : Assembly String String Unit :=
  [⟨⟨"room","",()⟩,[⟨"sound","bell"⟩,⟨"view","head"⟩]⟩,
   ⟨⟨"bell","",()⟩,[]⟩,⟨⟨"head","",()⟩,[]⟩]

def joints (turn : Rotation3) : String → String → String → Option Joint3
  | "room","sound","bell" => some {socket := {position := ⟨2,0,0⟩}}
  | "room","view","head" => some {socket := {rotation := turn}}
  | _,_,_ => none

def path : SpatialAudio String :=
  {curve := {inner := 2, outer := 5}, source := ["sound"], listener := ["view"]}
def screen : AudioBarrier :=
  {bounds := ⟨⟨1,-1,-1⟩,⟨1,1,1⟩⟩, transmission := 1/2}
def channels (turn : Rotation3) :=
  (path.stereo scene "room" (joints turn) {} [screen] {width := 4}).toOption

#guard channels .identity == some ⟨1/8,3/8⟩
#guard channels {q := ⟨0,0,1,0⟩} == some ⟨3/8,1/8⟩
end AudioExamples.Turn
```

{name Gamelib.StereoPan}`StereoPan` uses the source's lateral offset from the listening point along the listener's local X axis. Positive X points right. A centered source splits evenly. At or beyond the positive width, the entire signal goes right. Set the width in the same length unit as the model coordinates.

{name Gamelib.SpatialAudio.stereo}`SpatialAudio.stereo` applies {ref "audio-barriers"}[distance and barrier attenuation] before panning. {name Gamelib.SpatialAudio.stereo_total}`stereo_total` proves the two linear gains sum to the mono multiplier. The model omits differences in arrival time. The sum of squared gains can vary with position.

# Check four outputs and the stereo mix
%%%
tag := "audio-four-outputs"
%%%

A bell sounds two metres to the right and one metre behind the listener.
The side limit is four metres. The depth limit is two metres.
Each axis sends three quarters of the gain toward the bell.

Import `Gamelib.Presentation.SpatialAudio.Pan`.

```lean
namespace AudioExamples.FourOutputs
open Gamelib

def lateral : StereoPan := {width := 4}
def depth : StereoPan := {width := 2}
def bell := lateral.splitQuad depth 2 1 (1/2)

#guard bell.front == ⟨1/32,3/32⟩
#guard bell.rear == ⟨3/32,9/32⟩
#guard bell.total == 1/2
#guard bell.stereo == lateral.splitGain 2 (1/2)

end AudioExamples.FourOutputs
```

{name Gamelib.StereoPan.splitQuad}`StereoPan.splitQuad` takes listener offsets in X and Z, then a linear gain.
Positive X points right. Positive Z points rearward. At either limit the opposite side gets zero gain.
{name Gamelib.QuadGain.stereo}`QuadGain.stereo` adds the front and rear outputs on each side.
{name Gamelib.StereoPan.splitQuad_stereo}`StereoPan.splitQuad_stereo` proves that this sum matches direct stereo panning at every depth.
The model excludes speaker calibration, phase and arrival delays.

# Schedule sound arrivals at both ears
%%%
tag := "audio-ear-arrivals"
%%%

A chime sounds at tick 20, two units to the listener's right. Each ear sits half a unit from the listening point. The sound travels half a unit per tick. The right ear receives the signal three ticks later and the left ear five ticks later.

Import `Gamelib.Presentation.SpatialAudio.Mounted`.

```lean
namespace AudioExamples.Ears
open Gamelib

def sound : SoundTravel := {speed := 1/2, halfSpan := 1/2}
#guard sound.delay ⟨0,0,0⟩ == 0
#guard sound.delay ⟨1,1,0⟩ == 3
#guard sound.arrivals ⟨2,0,0⟩ 20 == ⟨25,23⟩

def room : Assembly String String Unit :=
  [⟨⟨"room","",()⟩,[⟨"source","chime"⟩,⟨"view","head"⟩]⟩,
   ⟨⟨"chime","",()⟩,[]⟩,⟨⟨"head","",()⟩,[]⟩]

def frames (turn : Rotation3) : String → String → String → Option Joint3
  | "room","source","chime" => some {socket := {position := ⟨2,0,0⟩}}
  | "room","view","head" => some {socket := {rotation := turn}}
  | _,_,_ => none

def path : SpatialAudio String :=
  {curve := {inner := 2, outer := 5}, source := ["source"], listener := ["view"]}
def times (turn : Rotation3) :=
  (path.arrivals room "room" (frames turn) {} sound 20).toOption

#guard times .identity == some ⟨25,23⟩
#guard times {q := ⟨0,0,1,0⟩} == some ⟨23,25⟩
end AudioExamples.Ears
```

{name Gamelib.SoundTravel.delay}`SoundTravel.delay` returns the first elapsed tick when the wave covers the distance. {name Gamelib.SoundTravel.delay_le_iff}`delay_le_iff` compares squared distances, so an arrival exactly on a tick needs no extra tick. Use a positive speed in model units per tick. The default ear offset is zero.

{name Gamelib.SpatialAudio.arrivals}`SpatialAudio.arrivals` returns absolute ticks in left, right order. It uses the emission pose and the listener's local X axis. Both positions stay fixed during propagation. A silent path still has geometric arrival times. Use {ref "audio-stereo-pan"}[stereo gain] to decide how much signal reaches each channel.

# Catch a moving listener between ticks
%%%
tag := "audio-moving-listener"
%%%

A pulse starts one unit to the right of a listener. The wave expands one unit per tick. The listener moves right three units per tick, enters the wave at 1/4 tick and leaves at 1/2 tick. Checking positions only at integer ticks misses the encounter.

Import `Gamelib.Presentation.SpatialAudio.Travel`.

```lean
namespace AudioExamples.Moving
open Gamelib

def pulse : SoundTravel := {speed := 1, halfSpan := 1/2}
def offset : Vector3 := ⟨1,0,0⟩

#guard pulse.movingDelay offset ⟨3,0,0⟩ 10 == some (1,3/8)
#guard pulse.movingDelay offset ⟨-1,0,0⟩ 10 == none
#guard pulse.movingArrivals offset ⟨0,0,0⟩ 20 1 == (none,some 21)

-- Squared separation minus squared wave radius.
def gap : Quadratic := ⟨8,-6,1⟩
#guard gap.value 0 > 0 && gap.value 1 > 0
#guard gap.firstNonpositive 10 == some (1,3/8)
end AudioExamples.Moving
```

{name Gamelib.SoundTravel.movingDelay}`SoundTravel.movingDelay` takes the initial offset from the listener to the emission point and the listener velocity in units per tick. It also takes an inclusive deadline in elapsed ticks. It returns the first tick by which contact occurred and a rational time in range. The witness 3/8 minimizes the squared gap through tick 1. Entry occurred earlier. A result of `none` rules out contact through the deadline.

{name Gamelib.Quadratic.firstNonpositive}`Quadratic.firstNonpositive` uses binary search on integer deadlines. Each check minimizes the quadratic from time zero through that deadline. This also covers equal speeds, which cancel the quadratic term.

{name Gamelib.SoundTravel.movingArrivals}`SoundTravel.movingArrivals` uses listener coordinates and returns absolute ticks for each ear independently. {name Gamelib.SpatialAudio.movingArrivals}`SpatialAudio.movingArrivals` resolves the emission pose and accepts world-space velocity. The listener translates at constant velocity with fixed orientation. The wave stays centered at the emission point. Zero velocity agrees with the {ref "audio-ear-arrivals"}[stationary calculation] through the supplied deadline.

# Schedule a cue while a moving sound exceeds a level
%%%
tag := "audio-distance-window"
%%%

A tram passes a listener from tick 100 through tick 112. A visual cue should appear while the distance multiplier is at least 1/2. At ticks 102 and 106 the multiplier is exactly 1/2.

Import `Gamelib.Presentation.SpatialAudio.Window`.

```lean
namespace AudioExamples.TramCue
open Gamelib

def scene : Assembly String String Unit :=
  [⟨⟨"listener","",()⟩,[⟨"track","tram"⟩]⟩,⟨⟨"tram","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "listener","track","tram" => some {
      start := {socket := {position := ⟨-2,2,0⟩}}, socketEnd := ⟨4,2,0⟩ }
  | _,_,_ => none

def path : SpatialAudio String :=
  {curve := {inner := 1, outer := 3}, source := ["track"], listener := []}

def cue (level : Rat) (strict : Bool) :=
  (path.gainWindow scene "listener" motion 100 12 level strict).toOption.map
    (fun result => result.map fun w => (w.start,w.stop))

#guard cue (1/2) false == some (some (102,107))
#guard cue (1/2) true == some (some (103,106))
#guard cue 0 false == some (some (100,113))
#guard cue 0 true == some (some (100,109))
#guard cue 1 false == some none
end AudioExamples.TramCue
```

{name Gamelib.SpatialAudio.gainWindow}`SpatialAudio.gainWindow` returns a playback window with an exclusive stop. The default comparison includes equality. Set `strict` to `true` with a zero threshold to exclude silence. A zero-duration slide samples the start once. A valid slide with no qualifying sample returns `.ok none`. Missing mounts return placement errors.

{name Gamelib.SpatialAudio.gainWindow_iff}`gainWindow_iff` relates each tick to the {ref "audio-distance-gain"}[distance multiplier] before clip gain and mixing. Two binary searches locate the window on the {ref "assets-slide-contact"}[linear slide]. A peak between samples can fall outside every qualifying tick.
